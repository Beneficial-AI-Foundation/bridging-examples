// The axiom audit and the evidence labels. The allowed axioms are Lean's foundational axioms and
// the functions, constants and external types Aeneas left opaque.
import assert from 'node:assert/strict';

const foundationalAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);

/** The functions Aeneas left opaque, each an axiom of its example's Aeneas module, of type
 * `∀ args, Result T`. A function without arguments is an axiom `f : Result T`, like a constant. */
function opaqueFunctionNames(extractions, byName) {
  const names = new Set();
  for (const { module, functions = [] } of extractions) {
    for (const atom of functions.filter(f => f.is_opaque)) {
      const d = byName.get(atom.lean_name);
      assert(d, `Missing opaque function metadata: ${atom.lean_name}`);
      assert(d.module === module, `Wrong opaque function module: ${d.name}`);
      assert(d.kind === 'axiom' && d.returnsResult === true, `Opaque function must return a Result: ${d.name}`);
      names.add(d.name);
    }
  }
  return names;
}

/** The axioms of each example's Aeneas module that its translation.json lists under `list` as
 * not local. Each must pass `shape`, which `description` names in the error. */
function externalAxiomNames(extractions, byName, list, description, shape) {
  const names = new Set();
  for (const extraction of extractions) {
    for (const atom of (extraction[list] ?? []).filter(a => a.is_local === false)) {
      const d = byName.get(atom.lean_name);
      if (d?.kind !== 'axiom') continue;
      assert(d.module === extraction.module, `Wrong module for an opaque item: ${d.name}`);
      assert(shape(d), `${description}: ${d.name}`);
      names.add(d.name);
    }
  }
  return names;
}

/** The opaque functions, constants (`C : Result T`) and external types (`T : Type`) of all
 * examples, and their union, which the audit allows as axioms. None of these axioms can prove
 * `False`: `Result.fail .panic` is a value of `Result T` whatever the arguments, and a
 * universe has elements.
 * The checks read `returnsResult` and `isUniverse`, which Lean computes from the type itself. */
export function opaqueNames(extractions, declarations) {
  const byName = new Map(declarations.map(d => [d.name, d]));
  const functions = opaqueFunctionNames(extractions, byName);
  const constants = externalAxiomNames(extractions, byName, 'globals',
    'Opaque constant must be an axiom of type Result T', d => d.returnsResult === true);
  const types = externalAxiomNames(extractions, byName, 'types',
    'Opaque type must be an axiom of type Type', d => d.isUniverse === true);
  return { functions, constants, types, all: new Set([...functions, ...constants, ...types]) };
}

/** An assumption is a proposition-valued definition in a Spec or Bridge module, named
 * `*_assumption` or tagged `assumption_for`. Spec and Bridge theorems take assumptions as
 * hypotheses: deterministic contracts in Spec, distributions in Bridge. */
export function isAssumption(d) {
  const tagged = d.links?.some(l => l.role === 'assumption');
  const named = d.name.endsWith('_assumption');
  if (!tagged && !named) return false;
  assert(d.module.endsWith('.Spec') || d.module.endsWith('.Bridge'), `Assumptions belong in Spec or Bridge: ${d.name}`);
  assert(d.kind === 'definition' && d.returnsProp && !d.isProof,
    `An assumption must be a proposition-valued definition: ${d.name}`);
  return true;
}

/** Fails on an axiom that is neither foundational nor an opaque function, constant or type. */
export function auditDeclarations(declarations, opaque) {
  for (const d of declarations) {
    const untrusted = d.axioms.filter(a => !foundationalAxioms.has(a) && !opaque.has(a));
    assert.equal(untrusted.length, 0, `${d.name} depends on unchecked axioms: ${untrusted}`);
  }
}

/** The status shown for `d`, and its opaque dependencies. */
export function declarationEvidence(d, opaque) {
  const opaqueDependencies = d.axioms.filter(a => opaque.has(a));
  const untrusted = d.axioms.some(a => !foundationalAxioms.has(a) && !opaque.has(a));
  return { opaqueDependencies,
    status: untrusted ? 'axiom-dependent'
      : d.projectionOf ? 'structure field'
      : isAssumption(d) ? 'assumption'
      : d.kind === 'theorem' ? opaqueDependencies.length ? 'checked theorem (opaque boundary)' : 'checked theorem'
      : d.returnsProp ? d.kind === 'type' ? 'proposition structure' : 'proposition (not a proof)' : d.kind };
}

/** A theorem, not a structure field, that passes the audit. */
export function isCheckedTheorem(d) {
  return !d.projectionOf && d.kind === 'theorem' &&
    ['checked theorem', 'checked theorem (opaque boundary)'].includes(d.status);
}
