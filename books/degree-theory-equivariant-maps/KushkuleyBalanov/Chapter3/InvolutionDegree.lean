module

public import TopComb.Index.InvolutionDegree.IntegralDegree
public import TopComb.Index.InvolutionDegree.ProjectiveExample

/-!
# Chapter 3. Degrees of equivariant maps for the group of order two

Corollary 3.11 of Kushkuley and Balanov (p. 53) concerns actions of a group `G` of order two on
closed connected smooth manifolds `M` and `N` of the same dimension, where the fixed set of `N` is
connected. The degree of an equivariant map is expressed modulo two by the degrees of its
restrictions to the components of the fixed set of `M` that have the dimension of the fixed set of
`N`.

* `corollary_3_11` is the formula for degrees modulo two, for all closed connected manifolds. The
  components of the fixed set of `M` have at most the dimension of the fixed set of `N`, and all
  coefficients are one.
* `corollary_3_11_oriented` and `corollary_3_11_integral` are the formulas for integral degrees.
* `corollary_3_11_dimension_condition` shows that the bound on the dimensions is needed, for `M` the
  product of a sphere and a projective space and `N` a sphere.

The degree modulo two is `TopComb.InvolutionDegree.degreeModTwo`, and the dimension of a component
is its covering dimension, which is the dimension as a manifold. An action of a group of order two
is semifree, so this is not a hypothesis. The fixed set of `M` has finitely many components
(`finite_components`).
-/

@[expose] public section

noncomputable section

open Set Module MulAction TauCeti TopComb TopComb.InvolutionDegree
open scoped Manifold ContDiff

namespace KushkuleyBalanov

/-- The restriction of an equivariant map to the fixed sets. -/
def fixedPointsMap (G : Type*) [Group G] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MulAction G M] [MulAction G N] (f : C(M, N)) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) :
    C(fixedPoints G M, fixedPoints G N) :=
  ⟨fun x => ⟨f x, fun g => by rw [← hf, x.2 g]⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

section Involution

/-- An action of a group of order two is given by an involution. -/
theorem exists_involution {G : Type*} [Group G] (hG : Nat.card G = 2) :
    ∃ g : G, g * g = 1 ∧ ∀ h : G, h = 1 ∨ h = g := by
  obtain ⟨g, hg, h⟩ := (Nat.card_eq_two_iff' (1 : G)).1 hG
  refine ⟨g, by_contra fun h1 => hg (mul_eq_left.1 (h _ h1)), fun a => ?_⟩
  exact or_iff_not_imp_left.2 fun h1 => h a h1

theorem fixedPoints_eq_of_involution {G X : Type*} [Group G] [MulAction G X] {g : G}
    (hg : ∀ h : G, h = 1 ∨ h = g) : fixedPoints G X = {x | g • x = x} := by
  ext x
  refine ⟨fun h => h g, fun h a => ?_⟩
  rcases hg a with rfl | rfl
  · exact one_smul _ x
  · exact h

end Involution

variable {G : Type*} [Group G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] [MulAction G N]
  [ContMDiffConstSMul 𝓘(ℝ, E') ∞ G N] {n k : ℕ}

omit [ConnectedSpace M] in
/-- The fixed set of a smooth action of a group of order two on a closed manifold has finitely many
components, each of which is locally Euclidean of a dimension that is at most that of the
manifold. -/
theorem exists_dimension_fixedPoints (hG : Nat.card G = 2) (hE : finrank ℝ E = n) :
    Finite (ConnectedComponents (fixedPoints G M)) ∧ CompactSpace (fixedPoints G M) ∧
      ∃ m : ConnectedComponents (fixedPoints G M) → ℕ,
        (∀ x : fixedPoints G M, IsLocallyEuclideanAt x (m x)) ∧ ∀ c, m c ≤ n := by
  obtain ⟨g, hg, hg'⟩ := exists_involution hG
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x := contMDiff_const_smul g
  let t : C(M, M) := ⟨fun x => g • x, hs.continuous⟩
  have ht : ∀ x, t (t x) = x := fun x => by
    change g • g • x = x
    rw [smul_smul, hg, one_smul]
  rw [fixedPoints_eq_of_involution hg']
  obtain ⟨m, hm⟩ := exists_dimension ht hs hE
  exact ⟨finite_connectedComponents_fix ht hs,
    isCompact_iff_compactSpace.1 (isClosed_fix t).isCompact, m, hm⟩

omit [ConnectedSpace M] in
/-- The fixed set of a smooth action of a group of order two on a closed manifold has finitely many
components. -/
theorem finite_components (hG : Nat.card G = 2) (hE : finrank ℝ E = n) :
    Finite (ConnectedComponents (fixedPoints G M)) := (exists_dimension_fixedPoints hG hE).1

open Classical in
/-- **Corollary 3.11** (p. 53), for degrees modulo two. Let a group of order two act smoothly on
closed connected manifolds `M` and `N` of dimension `n`. Let the fixed set of `N` be connected of
dimension `k`, and let the components of the fixed set of `M` have dimension at most `k`. Then the
degree modulo two of an equivariant map is the sum of the degrees modulo two of its restrictions to
the components of dimension `k`. -/
theorem corollary_3_11 (hG : Nat.card G = 2) (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
    [ConnectedSpace (fixedPoints G N)] (hk : coveringDim (fixedPoints G N) = k)
    [Fintype (ConnectedComponents (fixedPoints G M))]
    (hdim : ∀ c : ConnectedComponents (fixedPoints G M), coveringDim (component c) ≤ k)
    (f : C(M, N)) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) :
    degreeModTwo n f = ∑ c : ConnectedComponents (fixedPoints G M) with
      coveringDim (component c) = k,
        degreeModTwo k ((fixedPointsMap G f hf).comp (incl (component c))) := by
  obtain ⟨-, hc, m, hm, -⟩ := exists_dimension_fixedPoints (M := M) hG hE
  obtain ⟨-, hc', m', hm', -⟩ := exists_dimension_fixedPoints (M := N) hG hE'
  -- the dimensions are those of the local charts
  have hk' : ∀ y : fixedPoints G N, IsLocallyEuclideanAt y k := fun y => by
    have h1 : ∀ z : fixedPoints G N, IsLocallyEuclideanAt z (m' y) := fun z => by
      have h2 : (z : ConnectedComponents (fixedPoints G N)) = y :=
        Subsingleton.elim _ _
      exact h2 ▸ hm' z
    have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt fun z => ⟨_, h1 z⟩).1
    have h3 : m' y = k := by
      exact_mod_cast (coveringDim_eq_of_forall_isLocallyEuclideanAt h1).symm.trans hk
    exact h3 ▸ h1 y
  have hd := coveringDim_component hm
  have hmk : ∀ c, m c ≤ k := fun c => by exact_mod_cast (hd c).symm.trans_le (hdim c)
  have hfilter : (Finset.univ.filter fun c : ConnectedComponents (fixedPoints G M) =>
      coveringDim (component c) = k) = Finset.univ.filter fun c => m c = k := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, hd c]
    norm_cast
  rw [hfilter]
  -- the involution
  obtain ⟨g, hg, hg'⟩ := exists_involution hG
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x := contMDiff_const_smul g
  have hs' : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ fun y : N => g • y := contMDiff_const_smul g
  have h1 : ∀ (X : Type) [MulAction G X] (x : X), g • g • x = x := fun X _ x => by
    rw [smul_smul, hg, one_smul]
  have key : ∀ (A : Set M) (B : Set N) (_ : A = {x | g • x = x}) (_ : B = {y | g • y = y})
      [ConnectedSpace B] (_ : ∀ y : B, IsLocallyEuclideanAt y k)
      [Fintype (ConnectedComponents A)] (m : ConnectedComponents A → ℕ)
      (_ : ∀ x : A, IsLocallyEuclideanAt x (m x)) (_ : ∀ c, m c ≤ k) (F : C(A, B))
      (_ : ∀ x, (F x : N) = f x), degreeModTwo n f =
        ∑ c with m c = k, degreeModTwo k (F.comp (incl (component c))) := by
    rintro A B rfl rfl _ hB _ m hm hmk F hF
    have h2 := degreeModTwo_eq_sum (t := ⟨fun x => g • x, hs.continuous⟩)
      (t' := ⟨fun y => g • y, hs'.continuous⟩) (h1 M) (h1 N) hs hs' hE hE' hB hm hmk f (hf g)
    rw [h2]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    exact ContinuousMap.ext fun x => Subtype.ext (hF x).symm
  exact key _ _ (fixedPoints_eq_of_involution hg') (fixedPoints_eq_of_involution hg') hk' m hm hmk
    (fixedPointsMap G f hf) fun _ => rfl

open Classical in
/-- **Corollary 3.11** (p. 53), for the integral degree of an equivariant map of oriented manifolds.
The components of the fixed set need not be orientable, and the action need not preserve the
orientations. -/
theorem corollary_3_11_oriented (hG : Nat.card G = 2) (hE : finrank ℝ E = n)
    (hE' : finrank ℝ E' = n) (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N E' n)
    [ConnectedSpace (fixedPoints G N)] (hk : coveringDim (fixedPoints G N) = k)
    [Fintype (ConnectedComponents (fixedPoints G M))]
    (hdim : ∀ c : ConnectedComponents (fixedPoints G M), coveringDim (component c) ≤ k)
    (f : C(M, N)) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) :
    (o.degree o' hE f : ZMod 2) = ∑ c : ConnectedComponents (fixedPoints G M) with
      coveringDim (component c) = k,
        degreeModTwo k ((fixedPointsMap G f hf).comp (incl (component c))) := by
  rw [← degreeModTwo_eq_degree o o' hE hE']
  exact corollary_3_11 hG hE hE' hk hdim f hf

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [ChartedSpace F' (fixedPoints G N)]

open Classical in
/-- **Corollary 3.11** (p. 53), as a congruence of integral degrees. The manifolds, the fixed set of
`N` and the components of dimension `k` of the fixed set of `M` are oriented. -/
theorem corollary_3_11_integral (hG : Nat.card G = 2) (hE : finrank ℝ E = n)
    (hE' : finrank ℝ E' = n) (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N E' n)
    [ConnectedSpace (fixedPoints G N)] (hF : finrank ℝ F = k) (hF' : finrank ℝ F' = k)
    (hk : coveringDim (fixedPoints G N) = k) [Fintype (ConnectedComponents (fixedPoints G M))]
    (hdim : ∀ c : ConnectedComponents (fixedPoints G M), coveringDim (component c) ≤ k)
    [∀ c : {c : ConnectedComponents (fixedPoints G M) // coveringDim (component c) = k},
      ChartedSpace F (component c.1)]
    (p : ∀ c : {c : ConnectedComponents (fixedPoints G M) // coveringDim (component c) = k},
      HomologicalOrientation (component c.1) F k)
    (p' : HomologicalOrientation (fixedPoints G N) F' k) (f : C(M, N))
    (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) :
    o.degree o' hE f ≡
      ∑ c : {c : ConnectedComponents (fixedPoints G M) // coveringDim (component c) = k},
        (p c).degree p' hF ((fixedPointsMap G f hf).comp (incl (component c.1))) [ZMOD 2] := by
  obtain ⟨-, hc, m, hm, -⟩ := exists_dimension_fixedPoints (M := M) hG hE
  obtain ⟨-, hc', -⟩ := exists_dimension_fixedPoints (M := N) hG hE'
  have := locallyConnectedSpace_of_isLocallyEuclideanAt fun x : fixedPoints G M => ⟨_, hm x⟩
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).1 ?_
  rw [corollary_3_11_oriented hG hE hE' o o' hk hdim f hf, Int.cast_sum, Finset.sum_subtype
    (p := fun c : ConnectedComponents (fixedPoints G M) => coveringDim (component c) = k) _
    (fun c => by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := connectedSpace_component c.1
  have : CompactSpace (component c.1) :=
    isCompact_iff_compactSpace.1 (isClosed_component c.1).isCompact
  exact degreeModTwo_eq_degree (p c) p' hF hF' _

open Classical ProjectiveExample in
/-- **The bound on the dimensions in Corollary 3.11** (p. 53). For `k, r ≥ 1`, the product of the
sphere `S^k` and the projective space of dimension `r + 1` and the sphere of dimension `k + r + 1`
have smooth involutions such that the fixed set of the second is connected of dimension `k`, and
such that the degree modulo two of an equivariant map is not a sum of multiples of the degrees
modulo two on the components of dimension `k`, with coefficients that depend only on the
involutions. The fixed set of the first has a component of dimension `k + r`. -/
theorem corollary_3_11_dimension_condition {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    [Fintype (ConnectedComponents (Fix (sourceMap k r)))] :
    ConnectedSpace (Source k r) ∧ ConnectedSpace (Target k r) ∧
      (∀ x, sourceMap k r (sourceMap k r x) = x) ∧ (∀ y, targetMap k r (targetMap k r y) = y) ∧
      ContMDiff 𝓘(ℝ, Model k r) 𝓘(ℝ, Model k r) ∞ (sourceMap k r) ∧
      ContMDiff (𝓡 (k + r + 1)) (𝓡 (k + r + 1)) ∞ (targetMap k r) ∧
      ConnectedSpace (Fix (targetMap k r)) ∧ coveringDim (Fix (targetMap k r)) = k ∧
      ¬∃ a : ConnectedComponents (Fix (sourceMap k r)) → ZMod 2,
        ∀ (f : C(Source k r, Target k r)) (hf : ∀ x, f (sourceMap k r x) = targetMap k r (f x)),
          degreeModTwo (k + r + 1) f = ∑ c : ConnectedComponents (Fix (sourceMap k r)) with
            coveringDim (component c) = k,
              a c * degreeModTwo k ((fixMap f hf).comp (incl (component c))) := by
  have h1 := connectedSpace_source r hk
  have h2 := connectedSpace_fix_targetMap k r hk
  have h3 := isLocallyEuclideanAt_fix_targetMap k r
  have h4 : CompactSpace (Fix (targetMap k r)) :=
    isCompact_iff_compactSpace.1 (isClosed_fix _).isCompact
  have h5 := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    fun y => ⟨_, h3 y⟩).1
  have h6 : CompactSpace (Fix (sourceMap k r)) :=
    isCompact_iff_compactSpace.1 (isClosed_fix _).isCompact
  refine ⟨h1, connectedSpace_sphere (k := k + r + 1) (by omega) Fact.out, sourceMap_sourceMap k r,
    sphereMap_sphereMap _ (ambientMap_ambientMap k r), contMDiff_sourceMap k r,
    contMDiff_targetMap k r, h2, coveringDim_eq_of_forall_isLocallyEuclideanAt h3, ?_⟩
  obtain ⟨m, hm, -⟩ := exists_dimension (sourceMap_sourceMap k r) (contMDiff_sourceMap k r)
    (finrank_model k r)
  have hfilter : (Finset.univ.filter fun c : ConnectedComponents (Fix (sourceMap k r)) =>
      coveringDim (component c) = k) = Finset.univ.filter fun c => m c = k := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, coveringDim_component hm c]
    norm_cast
  rw [hfilter]
  exact not_exists_coefficients hk hr hm

end KushkuleyBalanov
