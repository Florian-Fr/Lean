# Result map

Names below refer to the [arXiv v2 paper](https://arxiv.org/abs/2609.10402v2); use result names if numbering differs between renderings.

## Checked proofs

| Result | Lean source |
| --- | --- |
| Topological FLM index inequality | [Bounds.lean](TopologicalFLM/Bounds.lean), `topologicalFLM_index` |
| Real projective-space triangulations, lower and upper bounds | [Projective.lean](TopologicalFLM/Projective.lean), [ProjectiveUpper.lean](TopologicalFLM/ProjectiveUpper.lean) |
| Mod-two cohomology of $\mathbb{RP}^d$. The antipodal class $w$ has $w^j$ as the unique nonzero class in degrees $1\le j\le d$, and all higher groups vanish. | [RealProjectivePowers.lean](TopologicalFLM/RealProjectivePowers.lean), [RealProjectiveGenerators.lean](TopologicalFLM/RealProjectiveGenerators.lean) |
| Grassmannian duality over $\mathbb R$ and $\mathbb C$, and vertex bounds for lines and hyperplanes | [GrassmannDuality.lean](TopologicalFLM/GrassmannDuality.lean), [GrassmannProjective.lean](TopologicalFLM/GrassmannProjective.lean), [FaceProductsAndLines.lean](TopologicalFLM/FaceProductsAndLines.lean) |
| On $G_k(\mathbb R^n)$ with $0<k<n$, one mod-two class has nonzero powers through $\max(k,n-k)$. The orientation-cover estimate gives the paper's real Grassmannian vertex bound whenever $\min(k,n-k)\le 71\,663\,616\,000$. | [GrassmannHeight.lean](TopologicalFLM/GrassmannHeight.lean), [GrassmannOrientation.lean](TopologicalFLM/GrassmannOrientation.lean) |
| The complex Stiefel manifold of $k$-frames in $\mathbb C^n$ is $2(n-k)$-connected. For $0<k<n$, the frame fibration gives $\pi_1(G_k)=0$, $\pi_2(G_k)\cong H_2(G_k;\mathbb Z)\cong\mathbb Z$, and $H^2(G_k;M)\cong M$ for any abelian $M$. | [ComplexStiefel.lean](TopologicalFLM/ComplexStiefel.lean), [GrassmannHomotopy.lean](TopologicalFLM/GrassmannHomotopy.lean), [GrassmannDegreeTwo.lean](TopologicalFLM/GrassmannDegreeTwo.lean) |
| For $0<r<n$, a single map from $\mathbb{RP}^{\max(r,n-r)}$ to $G_r(\mathbb R^n)$ induces an injection on mod-two homology in every degree. | [RealGrassmannDetection.lean](TopologicalFLM/RealGrassmannDetection.lean) |
| The inclusion $G_r(\mathbb C^n)\to G_r(\mathbb C^N)$ is $2(n-r)+1$-connected for $r<n<N$. A projective test detects integral powers of one degree-two class through exponent $\max(r,n-r)$ for $0<r<n$, yielding the vertex estimate in degree $2\max(r,n-r)$. | [GrassmannStability.lean](TopologicalFLM/GrassmannStability.lean), [GrassmannProjectiveDetection.lean](TopologicalFLM/GrassmannProjectiveDetection.lean) |
| Both inequalities in (34) for every $\mathrm{SO}(n)$, $n\ge 2$. The Spin class has a nonzero power of degree $2^{\lceil\log_2 n\rceil}-1$, detected on a product of two real projective spaces. | [SpinHeight.lean](TopologicalFLM/SpinHeight.lean), `special_orthogonal_verified` |
| In ranks $n\ge2$, $H^2(U(n);M)=H^2(SU(n);M)=0$ and both third cohomology groups are isomorphic to $M$ for every abelian group $M$. Degree three on $SU(n)$ and its product with the determinant class on $U(n)$ give unconditional vertex estimates. | [UnitaryStability.lean](TopologicalFLM/UnitaryStability.lean), [UnitaryLowDegrees.lean](TopologicalFLM/UnitaryLowDegrees.lean) |
| On the full flag manifold of $\mathbb C^n$, one integral degree-two class has a top power of infinite order at exponent $n(n-1)/2$. The top-power bound holds over every characteristic-zero commutative ring, and the full-dimensional vertex estimate holds in every rank. | [FlagManifoldBound.lean](TopologicalFLM/FlagManifoldBound.lean), [FlagCoefficientPowers.lean](TopologicalFLM/FlagCoefficientPowers.lean) |
| The inclusion $SU(m)\to SU(m+r)$ is $2m$-connected for $m>0$. For every abelian group $M$ and $n\ge 2$, $H^4(SU(n);M)=0$ and $H^4(U(n);M)\cong M$. | [SpecialUnitaryBlocks.lean](TopologicalFLM/SpecialUnitaryBlocks.lean) |
| For $m$ ordered orthogonal lines in $\mathbb C^N$ with $m\le N$, the degree-two vertex estimate holds in real dimension $m(2N-m-1)$. The staircase of line classes survives every injective change of integral coefficients. For the line–hyperplane incidence variety in $\mathbb C^N$ the degree is $4N-6$ for $N\ge 2$. | [FlagStaircase.lean](TopologicalFLM/FlagStaircase.lean), [LineHyperplaneFlags.lean](TopologicalFLM/LineHyperplaneFlags.lean) |
| The column lines identify $U(n)/T^n$ with the space of $n$ ordered orthogonal lines. Both $U(n)/T^n$ and $GL_n(\mathbb C)/B$, for the upper triangular subgroup $B$, satisfy the vertex estimate in degree $n(n-1)$. | [UnitaryTorusFlags.lean](TopologicalFLM/UnitaryTorusFlags.lean) |
| In rank two the full flag manifold is the complex projective line. In every rank, a product of $\lfloor n/2\rfloor$ integral degree-two classes pairs to one with an explicit product cycle. | [FlagRankTwo.lean](TopologicalFLM/FlagRankTwo.lean), [FlagCupLength.lean](TopologicalFLM/FlagCupLength.lean) |
| On a closed nonempty symplectic $2m$-manifold with $m>0$, the symplectic volume is positive and the class of the top wedge power is nonzero in ordinary de Rham cohomology. The vertex estimate for closed surfaces follows directly from mod-two top homology. | [SymplecticVolume.lean](TopologicalFLM/SymplecticVolume.lean) |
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
- For complex Grassmannians of rank and corank greater than one, the full Plücker power and the resulting full-dimensional bound still use the rational Borel presentation. See [GrassmannWhitney.lean](TopologicalFLM/GrassmannWhitney.lean).
- For arbitrary real rank and corank, the proof using the rational Pontryagin power still takes the Whitney-sum data and the even-rank Borel chart. The orientation-cover proof above gives an independent range for the vertex bound. See [GrassmannWhitney.lean](TopologicalFLM/GrassmannWhitney.lean).
- The rank-dependent bounds for $U(n)$ and $SU(n)$ both follow from the unitary Chern suspension and Wu data. Degree-three restriction is an isomorphism, so naturality detects the required iterates on $SU(n)$. See [UnitaryDetection.lean](TopologicalFLM/UnitaryDetection.lean).
- The higher-dimensional symplectic vertex estimate follows from a multiplicative map from de Rham to real singular cohomology that is injective in top degree. See [SymplecticVolume.lean](TopologicalFLM/SymplecticVolume.lean).
- The [unordered configuration-space bound](TopologicalFLM/ConfigurationQuotients.lean) has a checked proof via the ordering cover. Its alternative braid-group proof still uses literature inputs.

[Audit.lean](Audit.lean) lists the checked declarations. Use `#check` on a declaration to see its exact hypotheses.
