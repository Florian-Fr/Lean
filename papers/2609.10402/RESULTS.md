# Result map

Names below refer to the [arXiv v2 paper](https://arxiv.org/abs/2609.10402v2); use result names if numbering differs between renderings.

## Checked proofs

| Result | Lean source |
| --- | --- |
| Topological FLM index inequality | [Bounds.lean](TopologicalFLM/Bounds.lean), `topologicalFLM_index` |
| Real projective-space triangulations, lower and upper bounds | [Projective.lean](TopologicalFLM/Projective.lean), [ProjectiveUpper.lean](TopologicalFLM/ProjectiveUpper.lean) |
| Low-dimensional Postnikov factorization | [PostnikovFactor.lean](TopologicalFLM/PostnikovFactor.lean), `postnikov_factor` |
| Complex and quaternionic projective-space vertex bounds | [ComplexProjectiveBound.lean](TopologicalFLM/ComplexProjectiveBound.lean), [ProjectiveGenerators.lean](TopologicalFLM/ProjectiveGenerators.lean) |
| Exact Stiefel–Whitney height; cohomology algebra and cup length | [VerifiedHeightMachine.lean](TopologicalFLM/VerifiedHeightMachine.lean), [VerifiedSingularAlgebra.lean](TopologicalFLM/VerifiedSingularAlgebra.lean) |
| Sharper VC bound for partial sign matrices | [VCBound.lean](TopologicalFLM/VCBound.lean), `Sign.vc_bound` |
| Projective covering numbers $d^{-1}\log C_d(t)\to-\log\sin t$ for $0<t\le\pi/2$, and the direct Rips index bound (50) | [ProjectiveCoveringRate.lean](TopologicalFLM/ProjectiveCoveringRate.lean), `covering_log_rate`, `fixed_angle_covering` |
| Fixed-angle Rips index bound by cap estimates | [RipsCapRate.lean](TopologicalFLM/RipsCapRate.lean), `fixed_angle_cap` |

## Checked deductions with explicit literature inputs

- [Spherical-code rate](TopologicalFLM/FixedAngle.lean): `fixed_angle` takes the Kabatiansky–Levenshtein bound as an argument (`CodeInput`).
- [Symplectic manifolds](TopologicalFLM/Symplectic.lean), [Grassmannians and flags](TopologicalFLM/Grassmannians.lean), [real Grassmannians](TopologicalFLM/GrassmannWhitney.lean), and [orthogonal groups](TopologicalFLM/OrthogonalPresentation.lean) use named cohomology inputs. The unitary-group deductions use classical cohomology and Steenrod-operation inputs.
- The [unordered configuration-space bound](TopologicalFLM/ConfigurationQuotients.lean) has a checked proof via the ordering cover. Its alternative braid-group proof still uses literature inputs.

[Audit.lean](Audit.lean) lists the checked declarations. Use `#check` on a declaration to see its exact hypotheses.
