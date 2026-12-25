# Modifications

The source is `qinz1yang/differential-geometry` at revision
`260d78bde1734eea2c25ed8b015c254d680f481f`. This file describes the changes that generalize the
smooth h-cobordism theorem. The renamed declarations of four other files are listed in `README.md`,
and the section *Newman's theorem for connected pairs* at the end describes a change of five further
files that belong to the proof of the topological Poincaré theorem.

## Purpose

Upstream proves the h-cobordism theorem for a strip `f⁻¹[a, b]` that is compact. Here the strip only
has to be *tame* (`TameStrip`, `Topology/Morse/Strip/Defs.lean`): there are a complete smooth field
`V` and a closed compact set `K` such that off `K` the rate of change of `f` along `V` lies in
`[-1, 0]`, and is `-1` at the points of the strip. A compact strip is tame. The strip of a manifold
with a product structure near infinity is tame as well.

The main result is `DifferentialGeometry.Topology.hcobordism_strip_of_tame`
(`Topology/Cobordism/HCobordism.lean`): under the assumptions of the h-cobordism theorem, with
`TameStrip` in place of compactness, `f` can be replaced by a smooth function without critical
points in the strip that agrees with `f` outside a compact subset of the open strip. The upstream
theorems `hcobordism_strip` and `hcobordism_strip_of_homotopyEquivInclusion` keep their statements;
they are the compact case.

## Principle

* `MorseStrip` has the field `tame : TameStrip I f a b` in place of `compact`.
* `ModifiedWithin f a b g` has the third component `eqOff`: `g = f` off a compact closed set.
* The fields of `GradientLikeStrip` and of its relatives are complete, in place of compactly
  supported, and have the rate `-1` in the strip off a compact set.
* Completeness is preserved when a field is changed on a compact set. The segments of flow lines in
  the strip that start in a compact set lie in a compact set.

## Added files

| File | Contents |
|---|---|
| `Topology/Morse/Strip/CompleteField.lean` | Completeness is decided off a compact set; hulls of flow lines in the strip are compact |
| `Topology/Morse/Strip/Foundations/TameField.lean` | A complete field of rate `-1` near the critical-point-free part of a tame strip |

## Changed files

Every file begins with a comment that refers to this list.

### `Topology/Morse/Strip`

| File | Change |
|---|---|
| `Strip/Defs.lean` | `TameStrip` with its basic properties; `MorseStrip.tame`; `ModifiedWithin.eqOff` |
| `Strip/Substrip.lean` | Substrips and modified strips are tame |
| `Strip/StripConnected.lean` | Topology on `M` as a variable, for `ModifiedWithin` |
| `Strip/StripFlow/Defs.lean` | The flow of a complete field; completeness after a change on a compact set |
| `Strip/StripFlow.lean` | Smoothness of the flow of a complete field; compact hulls of flow lines |
| `Strip/TrajectoryCutoff.lean` | The cutoff functions vanish off a compact set |
| `Strip/Foundations/CriticalFinite.lean` | The critical set is compact because the strip is tame |
| `Strip/Foundations/GradientLike/Defs.lean` | `GradientLikeStrip.complete` in place of `compact` |
| `Strip/Foundations/GradientLike.lean` | Construction of the complete gradient-like field |
| `Strip/Foundations/RelativePerturbation.lean` | The perturbation to a Morse function has compact support |

### `Topology/Morse/Rearrangement`, `IsotopyExtension`, `StableManifold`

| File | Change |
|---|---|
| `IsotopyExtension.lean` | Completeness of the field changed along an isotopy |
| `Rearrangement/DistinctValues.lean` | `eqOff` for the shifted function |
| `Rearrangement/EqualIndexPosition.lean` | An `omit` that does not apply is removed |
| `Rearrangement/NegDual.lean` | `TameStrip.neg`: the strip of `-f` is tame |
| `Rearrangement/Rearrange.lean` | `eqOff` for the rearranged function, from a cutoff that vanishes off a compact set |
| `Rearrangement/Swap.lean` | Passes on the support of the cutoff |
| `Rearrangement/Transversality.lean` | Completeness of the perturbed field |
| `StableManifold/Capture.lean` | An `omit` that does not apply is removed |

### `Topology/Morse/Cancellation`

| File | Change |
|---|---|
| `Cancellation/Setup/Isolate.lean` | `eqOff` and tameness for the function with two isolated critical points |
| `Cancellation/Setup/CancelField.lean` | The flow tube is compact as part of a compact hull of flow lines |
| `Cancellation/Flow/CancelFlow.lean`, `CancelFlowBack.lean`, `CancelFlowP.lean` | The flow of the complete cancelling field; crossing times off a compact set |
| `Cancellation/CancelFunction.lean` | The function without the two critical points agrees with `f` off a compact set: the interpolation uses the time of the flow at both ends of the strip |
| `Cancellation/Crossing/CrossFieldDefs.lean`, `CrossFieldBand.lean`, `CrossFieldDynamics.lean`, `CrossingField.lean`, `CrossingFlow.lean` | The crossing field is complete and has the rate `-1` off a compact set; the modification obtained from it satisfies `eqOff` |

### `Topology/Morse/Handle`

| File | Change |
|---|---|
| `Handle/PairInsertion.lean` | The inserted pair of critical points changes the function on a compact set |
| `Handle/Middle/Configuration/MiddleTransport.lean` | Completeness of the transported field |
| `Handle/Middle/Configuration/MiddleBlock.lean` | An `omit` that does not apply is shortened |
| `Handle/Partners/PartnerMove.lean` | Passes on the support of the cutoff |
| `Handle/MiddleHandles.lean` | `exists_no_critical_of_middle_indices` returns the function without critical points; the diffeomorphism is constructed in `HCobordism.lean` |

### `Topology/Cobordism`

| File | Change |
|---|---|
| `Topology/Cobordism/HCobordism.lean` | `hcobordism_strip_of_tame`; the upstream theorems follow from it |

### Files outside `Topology/Morse` and `Topology/Cobordism`

These three files contain lemmas that assume a compact strip and are used in the proof.

| File | Change |
|---|---|
| `Analysis/ODE/Flow/NoReturn.lean` | A compact set that contains the flow lines in the strip, in place of a compact strip |
| `Analysis/ODE/Flow/Lyapunov.lean` | The same |
| `Geometry/VectorField/Bump.lean` | The conclusion on the support of the field, and the assumptions used for it only, are removed |

## Newman's theorem for connected pairs

Newman's engulfing theorem moves an open set `U` of a manifold `M` over a polyhedron of dimension
`p` by a homeomorphism of `M`. Upstream it is proved under the assumption `NewmanConnectivity M U p`
that `πₖ(M) = 0` for `k ≤ p` and `πₖ(U) = 0` for `k < p`. The proof uses only that the pair `(M, U)`
is `p`-connected, and this is the assumption here: `U` is nonempty, every point of `M` can be joined
to `U`, and a map of a disk of dimension `≤ p` to `M` with boundary in `U` deforms into `U` relative
to the boundary. The deformation is expressed by the upstream structure `DiskMembrane`. The upstream
assumption implies the assumption here (`NewmanConnectivity.of_nullhomotopic`). The pair form is
needed for neighbourhoods `U` of the end of an open manifold.

The statements of the theorems named in `README.md` are unchanged.

### `Topology/Engulfing`

| File | Change |
|---|---|
| `Newman/Induction/NewmanProblem.lean` | The structure `NewmanConnectivity` with the fields `joined` and `compress` in place of `ambient` and `inside`, and its lemmas; `NewmanConnectivity.of_nullhomotopic`; `NewmanConnectivity.image` for homeomorphisms `M ≃ₜ N`; `NewmanConnectivity.pathConnectedSpace` is removed |
| `Newman/Membrane/NewmanMembranePreparation.lean` | The two uses of the connectivity |
| `Simplex/SimplexMembrane.lean` | `exists_affine_cone_membrane_of_compress`, from the upstream lemma `exists_affine_cone_membrane`; `exists_affine_cone_membrane_glue` assumes the compression of disks |
| `Simplex/ConeAttachment.lean` | `exists_face_cone_membrane` and `exists_vertex_cone_membrane` assume the compression of disks and of points |
| `CellEngulfing.lean` | `exists_enclosing_core_with_connectivity` uses `NewmanConnectivity.of_nullhomotopic` |
