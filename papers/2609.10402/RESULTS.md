# Result map

Names below refer to the [arXiv v2 paper](https://arxiv.org/abs/2609.10402v2); use result names if numbering differs between renderings.

## Checked proofs

| Result | Lean source |
| --- | --- |
| Topological FLM index inequality | [Bounds.lean](TopologicalFLM/Bounds.lean), `topologicalFLM_index` |
| Real projective-space triangulations, lower and upper bounds | [Projective.lean](TopologicalFLM/Projective.lean), [ProjectiveUpper.lean](TopologicalFLM/ProjectiveUpper.lean) |
| Mod-two cohomology of $\mathbb{RP}^d$. The antipodal class $w$ has $w^j$ as the unique nonzero class in degrees $1\le j\le d$, and all higher groups vanish. | [RealProjectivePowers.lean](TopologicalFLM/RealProjectivePowers.lean), [RealProjectiveGenerators.lean](TopologicalFLM/RealProjectiveGenerators.lean) |
| Grassmannian duality over $\mathbb R$ and $\mathbb C$, and vertex bounds for lines and hyperplanes | [GrassmannDuality.lean](TopologicalFLM/GrassmannDuality.lean), [GrassmannProjective.lean](TopologicalFLM/GrassmannProjective.lean), [FaceProductsAndLines.lean](TopologicalFLM/FaceProductsAndLines.lean) |
| Every real Grassmannian $G_k(\mathbb R^n)$ with $0<k<n$ has at least $\tfrac12\exp(\tfrac12\sqrt{\max(k,n-k)})$ vertices in any finite simplicial homotopy model. | [GrassmannOrientation.lean](TopologicalFLM/GrassmannOrientation.lean), `real_grassmannian_orientation_vertices` |
| The complex Stiefel manifold of $k$-frames in $\mathbb C^n$ is $2(n-k)$-connected. For $0<k<n$, the frame fibration gives $\pi_1(G_k)=0$, $\pi_2(G_k)\cong H_2(G_k;\mathbb Z)\cong\mathbb Z$, and $H^2(G_k;M)\cong M$ for any abelian $M$. | [ComplexStiefel.lean](TopologicalFLM/ComplexStiefel.lean), [GrassmannHomotopy.lean](TopologicalFLM/GrassmannHomotopy.lean), [GrassmannDegreeTwo.lean](TopologicalFLM/GrassmannDegreeTwo.lean) |
| Every $\mathrm{SO}(n)$ has the $n-1$ bound of (34) from its Spin double cover. The stronger exponent $2^{\lceil\log_2 n\rceil}-1$ is checked at powers of two and at $n=3$. | [SpinVertices.lean](TopologicalFLM/SpinVertices.lean) |
| In ranks $n\ge2$, $H^2(U(n);M)=H^2(SU(n);M)=0$ and both third cohomology groups are isomorphic to $M$ for every abelian group $M$. Degree three on $SU(n)$ and its product with the determinant class on $U(n)$ give unconditional vertex estimates. | [UnitaryStability.lean](TopologicalFLM/UnitaryStability.lean), [UnitaryLowDegrees.lean](TopologicalFLM/UnitaryLowDegrees.lean) |
| The full flag manifold of $\mathbb C^2$ is the complex projective line and satisfies its vertex bound | [FlagRankTwo.lean](TopologicalFLM/FlagRankTwo.lean), `flags_two_vertices` |
| Rational Grassmannian Borel ring, $c_1^j\ne 0$ for $0\le j\le ab$ in rank $a$ and corank $b$ | [GrassmannTopPower.lean](TopologicalFLM/GrassmannTopPower.lean), `first_pow_ne_zero_of_le` |
| Rational full-flag coinvariant ring, a linear form has nonzero power of degree $n(n-1)/2$ | [FlagTopPower.lean](TopologicalFLM/FlagTopPower.lean), `exists_linear_top_power` |
| Low-dimensional Postnikov factorization | [PostnikovFactor.lean](TopologicalFLM/PostnikovFactor.lean), `postnikov_factor` |
| Complex and quaternionic projective-space vertex bounds | [ComplexProjectiveBound.lean](TopologicalFLM/ComplexProjectiveBound.lean), [ProjectiveGenerators.lean](TopologicalFLM/ProjectiveGenerators.lean) |
| Exact Stiefel–Whitney height; cohomology algebra and cup length | [VerifiedHeightMachine.lean](TopologicalFLM/VerifiedHeightMachine.lean), [VerifiedSingularAlgebra.lean](TopologicalFLM/VerifiedSingularAlgebra.lean) |
| Sharper VC bound for partial sign matrices | [VCBound.lean](TopologicalFLM/VCBound.lean), `Sign.vc_bound` |
| Projective covering numbers $d^{-1}\log C_d(t)\to-\log\sin t$ for $0<t\le\pi/2$, and the direct Rips index bound (50) | [ProjectiveCoveringRate.lean](TopologicalFLM/ProjectiveCoveringRate.lean), `covering_log_rate`, `fixed_angle_covering` |
| Fixed-angle Rips index bound by cap estimates | [RipsCapRate.lean](TopologicalFLM/RipsCapRate.lean), `fixed_angle_cap` |

## Checked deductions with explicit literature inputs

- [Spherical-code rate](TopologicalFLM/FixedAngle.lean): `fixed_angle` takes the Kabatiansky–Levenshtein bound as an argument (`CodeInput`).
- For complex Grassmannians and full flags, the vertex estimates take the rational Borel presentation of the space. The Plücker and flag cup powers follow from these presentations. See [GrassmannWhitney.lean](TopologicalFLM/GrassmannWhitney.lean) and [FlagPresentation.lean](TopologicalFLM/FlagPresentation.lean).
- For a real Grassmannian of rank $k$ in $\mathbb R^n$, `real_grassmannian_of_chart` uses rational Pontryagin and Whitney-sum data and the real Borel chart for rank $2\lfloor k/2\rfloor$ and corank $2\lfloor(n-k)/2\rfloor$. See [GrassmannWhitney.lean](TopologicalFLM/GrassmannWhitney.lean).
- The sharper [orthogonal-group bound](TopologicalFLM/OrthogonalPresentation.lean) in (34) still uses the mod-two presentation in the remaining ranks.
- The rank-dependent bounds for $U(n)$ and $SU(n)$ both follow from the unitary Chern suspension and Wu data. Degree-three restriction is an isomorphism, so naturality detects the required iterates on $SU(n)$. See [UnitaryDetection.lean](TopologicalFLM/UnitaryDetection.lean).
- The general [symplectic-manifold bound](TopologicalFLM/Symplectic.lean) uses the symplectic volume class.
- The [unordered configuration-space bound](TopologicalFLM/ConfigurationQuotients.lean) has a checked proof via the ordering cover. Its alternative braid-group proof still uses literature inputs.

[Audit.lean](Audit.lean) lists the checked declarations. Use `#check` on a declaration to see its exact hypotheses.
