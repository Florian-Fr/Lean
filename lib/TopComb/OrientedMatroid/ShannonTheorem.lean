module

public import TopComb.OrientedMatroid.SimplicialRegions
public import TopComb.OrientedMatroid.VectorConfigurations

/-!
# Shannon's theorem on simplicial regions

Let `l i`, `i ∈ ι`, be `n` linear forms on a vector space of dimension `d` over an ordered field,
such that the hyperplanes `ker (l i)` are pairwise different and have only the origin in common.

* `AffineArrangement.two_mul_finrank_le_ncard_isWall`: every hyperplane is a wall of at least `2 d`
  simplicial regions.
* `AffineArrangement.two_mul_sub_le_ncard_not_isWall`: if the other hyperplanes have only the
  origin in common, then a hyperplane is not a wall of at least `2 (n - d)` simplicial regions.
* `AffineArrangement.two_mul_card_le_ncard_isSimplicialRegion`: **Shannon's theorem**: there are at
  least `2 n` simplicial regions.

The hypothesis of the second statement is needed: if the other hyperplanes have a common line, then
every region has the given hyperplane as a wall.

In both proofs a vector is attached to every simplicial region in question, and it is shown that
these vectors span a space of dimension `d` and `n - d`. For the first statement the vector is a
point of the region. For the second one it is a linear dependence of the forms, and the pairing of
this dependence with a family `w` of numbers measures how the walls of the region and the other
hyperplanes move apart when the hyperplane of `l i` is translated by `w i`. In both cases
`AffineArrangement.exists_top_simplicialCone` gives a region whose vector is not in the kernel of a
given linear form.

## References

* R. W. Shannon, *Simplicial cells in arrangements of hyperplanes*, Geom. Dedicata 8 (1979),
  179–187.
* J.-P. Roudneff, B. Sturmfels, *Simplicial cells in arrangements and mutations of oriented
  matroids*, Geom. Dedicata 27 (1988), 153–170.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.3.
-/

@[expose] public section

open Module Set

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {l : ι → V →ₗ[K] K} {σ : ι → SignType} {g : ι}

/-! ### Counting in opposite pairs -/

/-- A set of sign vectors that is closed under negation has twice as many elements as its part with
the sign `1` at an element where no vector of the set vanishes. -/
theorem ncard_eq_two_mul {S : Set (ι → SignType)} [Finite ι] (hS : ∀ σ ∈ S, -σ ∈ S)
    (h0 : ∀ σ ∈ S, σ g ≠ 0) : S.ncard = 2 * {σ ∈ S | σ g = 1}.ncard := by
  have h1 : S = {σ ∈ S | σ g = 1} ∪ {σ ∈ S | σ g = -1} := by
    ext σ
    refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
    rcases SignType.trichotomy (σ g) with h' | h' | h'
    · exact Or.inr ⟨h, h'⟩
    · exact absurd h' (h0 σ h)
    · exact Or.inl ⟨h, h'⟩
  have h2 : {σ ∈ S | σ g = -1} = Neg.neg '' {σ ∈ S | σ g = 1} := by
    ext σ
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨-σ, ⟨hS σ h, by rw [Pi.neg_apply, h', neg_neg]⟩, neg_neg σ⟩
    · rintro ⟨τ, ⟨h, h'⟩, rfl⟩
      exact ⟨hS τ h, by rw [Pi.neg_apply, h']⟩
  have h3 : Disjoint {σ ∈ S | σ g = 1} {σ ∈ S | σ g = -1} := by
    refine disjoint_left.2 fun σ h h' => ?_
    have := h.2.symm.trans h'.2
    exact absurd this (by decide)
  conv_lhs => rw [h1]
  rw [ncard_union_eq h3 (toFinite _) (toFinite _), h2, ncard_image_of_injective _ neg_injective,
    two_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If no linear form different from zero on `D` vanishes on the vectors `x σ`, `σ ∈ S`, then
`S` has at least `dim D` elements. -/
theorem finrank_le_ncard_of_forall {W T : Type*} [AddCommGroup W] [Module K W]
    {D : Submodule K W} {S : Set T} (hS : S.Finite) {x : T → W} (hx : ∀ σ ∈ S, x σ ∈ D)
    (h : ∀ f : W →ₗ[K] K, (∃ c ∈ D, f c ≠ 0) → ∃ σ ∈ S, f (x σ) ≠ 0) :
    finrank K D ≤ S.ncard := by
  classical
  have h1 : D = Submodule.span K (x '' S) := by
    refine le_antisymm (fun c hc => ?_) (Submodule.span_le.2 ?_)
    · by_contra hc'
      obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hc'
      obtain ⟨σ, hσ, h2⟩ := h f ⟨c, hc, hf⟩
      exact h2 (hf' (Submodule.subset_span ⟨σ, hσ, rfl⟩))
    · rintro _ ⟨σ, hσ, rfl⟩
      exact hx σ hσ
  have hfin := hS.image x
  have := hfin.fintype
  rw [h1]
  refine (finrank_span_le_card _).trans ?_
  rw [← ncard_eq_toFinset_card']
  exact ncard_image_le hS

/-! ### The regions with a given wall -/

section Walls

variable [Finite ι] [FiniteDimensional K V]

/-- **Shannon's theorem, first part**: if the hyperplanes of the forms `l i` have only the origin in
common, then each of them is a wall of at least `2 d` simplicial regions, where `d` is the dimension
of the space (compare G. M. Ziegler, *Lectures on Polytopes*, p. 208). -/
theorem two_mul_finrank_le_ncard_isWall (hl : HasTrivialKernel l) (h0 : ∀ i, l i ≠ 0) (g : ι) :
    2 * finrank K V ≤ {σ | IsSimplicialRegion l σ ∧ IsWall l σ g}.ncard := by
  classical
  rw [ncard_eq_two_mul (g := g) (S := {σ | IsSimplicialRegion l σ ∧ IsWall l σ g})
    (fun σ h => ⟨h.1.neg, h.2.neg⟩) fun σ h => ne_zero_of_mem_regions h.1.1 g]
  refine Nat.mul_le_mul_left 2 ?_
  set S := {σ ∈ {σ | IsSimplicialRegion l σ ∧ IsWall l σ g} | σ g = 1} with hS
  -- a point in every region
  choose! x hx hxσ using fun σ (hσ : σ ∈ S) => hσ.1.1.1
  rw [← finrank_top K V]
  refine finrank_le_ncard_of_forall (toFinite S) (x := x) (fun _ _ => Submodule.mem_top) ?_
  rintro ψ ⟨c, -, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, finrank K V = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := finrank_zero_iff.1 h
    exact hc (by rw [Subsingleton.elim c 0, map_zero])
  have hψ : ψ ≠ 0 := fun h => hc (by rw [h, LinearMap.zero_apply])
  -- it is enough to find a region for `ψ` or for `-ψ`
  suffices key : ∀ ψ : V →ₗ[K] K, ψ ≠ 0 → (∃ q, IsRayVector l q ∧ l g q = 1 ∧ 0 ≤ ψ q) →
      ∃ σ ∈ S, ψ (x σ) ≠ 0 by
    obtain ⟨q, hq, hgq⟩ := hl.exists_isRayVector (h0 g)
    have hq' : IsRayVector l ((l g q)⁻¹ • q) := ⟨smul_ne_zero (inv_ne_zero hgq) hq.1, fun y hy => by
      obtain ⟨c, hc⟩ := hq.2 y fun i hi => hy i (by rw [map_smul, hi, smul_zero])
      exact ⟨c * l g q, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hgq, mul_one, hc]⟩⟩
    have hgq' : l g ((l g q)⁻¹ • q) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hgq]
    rcases le_total 0 (ψ ((l g q)⁻¹ • q)) with h | h
    · exact key ψ hψ ⟨_, hq', hgq', h⟩
    · obtain ⟨σ, hσ, h1⟩ := key (-ψ) (neg_ne_zero.2 hψ) ⟨_, hq', hgq', by
        rwa [LinearMap.neg_apply, neg_nonneg]⟩
      exact ⟨σ, hσ, by rwa [LinearMap.neg_apply, neg_ne_zero] at h1⟩
  intro ψ hψ ⟨q, hq, hgq, hq0⟩
  obtain ⟨p, r, -, hp1, hr, hmax, hψr, hsign, hwall⟩ :=
    exists_top_simplicialCone hn hl (h0 g) ψ
  have hψp : 0 ≤ ψ p := hq0.trans (hmax q hq hgq)
  let b : Fin (n + 1) → V := Fin.cons p r
  have hb : IsSimplicialCone l b := by
    refine ⟨fun i => (hsign i).imp (fun h => Fin.cases h.1 h.2) fun h => Fin.cases h.1 h.2,
      fun k => ?_⟩
    induction k using Fin.cases with
    | zero => exact ⟨g, by simp [b, hp1], Fin.cases (fun h => absurd rfl h) fun m _ => hr m⟩
    | succ k =>
      obtain ⟨i, hi, hik, h1⟩ := hwall k
      exact ⟨i, hik, Fin.cases (fun _ => hi) fun m hm => h1 m fun h => hm (by rw [h])⟩
  have hκ : Fintype.card (Fin (n + 1)) = finrank K V := by rw [Fintype.card_fin, hn]
  have hbs := hb.exists_eq_sum hκ
  have hσg : coneSigns l b g = 1 := by
    have h1 := apply_sum_of_wall (f := l g) (b := b) (k := 0)
      (Fin.cases (fun h => absurd rfl h) fun m _ => hr m) fun _ => 1
    simp only [one_smul, one_mul] at h1
    rw [coneSigns, h1, sign_eq_one_iff]
    simp [b, hp1]
  have hσ : coneSigns l b ∈ S :=
    ⟨⟨hb.isSimplicialRegion hκ h0, (hb.isWall_iff hκ h0).2
      ⟨0, Fin.cases (fun h => absurd rfl h) fun m _ => hr m⟩⟩, hσg⟩
  refine ⟨_, hσ, ?_⟩
  -- the point of the region is a positive combination of the vectors of the cone
  choose w hw hw0 using hb.wall
  obtain ⟨c, hc, hxc⟩ := hb.exists_pos hκ hw hw0 (y := x (coneSigns l b)) fun k =>
    congrFun (hxσ _ hσ) (w k)
  have hψb : ∀ k, 0 ≤ ψ (b k) := Fin.cases hψp hψr
  obtain ⟨k, hk⟩ := exists_apply_ne_zero hbs hψ
  rw [hxc, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact (Finset.sum_pos' (fun k _ => mul_nonneg (hc k).le (hψb k))
    ⟨k, Finset.mem_univ k, mul_pos (hc k) ((hψb k).lt_of_ne' hk)⟩).ne'

end Walls

/-! ### The regions without a given wall -/

section NoWall

variable [Fintype ι] [FiniteDimensional K V]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- Forms without common zero except the origin span the dual space. -/
theorem HasTrivialKernel.span_eq_top (hl : HasTrivialKernel l) :
    Submodule.span K (range l) = ⊤ := by
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (range l))
  rw [← h, Submodule.dualAnnihilator_eq_top_iff, eq_bot_iff]
  intro x hx
  refine (Submodule.mem_bot K).2 (hl x fun i => ?_)
  exact (Submodule.mem_dualCoannihilator _).1 hx _ (Submodule.subset_span (mem_range_self i))

/-- To every simplicial region there is a linear dependence `x` of the forms such that, for every
family `w`, the number `∑ i, x i * w i` is the sum of the numbers `σ i * (l i v + w i)`, where `v`
is the point at which `l j v + w j = 0` for the walls `l j` of the region. -/
theorem IsSimplicialRegion.exists_dependence (hs : IsSimpleFamily K l)
    (h : IsSimplicialRegion l σ) :
    ∃ x ∈ VectorConfiguration.dependences K l, ∀ (w : ι → K) (v : V),
      (∀ j, IsWall l σ j → l j v + w j = 0) →
        ∑ i, x i * w i = ∑ i, (σ i : K) * (l i v + w i) := by
  classical
  obtain ⟨h1, J, hJ, h2⟩ := h
  have hmem : ∀ i, l i ∈ Submodule.span K (l '' J) := by
    intro i
    by_contra hi
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hi
    obtain ⟨z, rfl⟩ := (Module.evalEquiv K V).surjective f
    exact hf (eq_zero_of_forall h1 h2 (fun j hj =>
      hf' (Submodule.subset_span (mem_image_of_mem l hj))) i)
  have hc : ∀ i, ∃ c : ι → K, (∀ j ∉ J, c j = 0) ∧ l i = ∑ j, c j • l j := by
    intro i
    obtain ⟨c, hc, hci⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 (hmem i)
    refine ⟨c, fun j hj => ?_, ?_⟩
    · exact Finsupp.notMem_support_iff.1 fun h => hj ((Finsupp.mem_supported K c).1 hc h)
    · rw [← hci, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      exact fun _ => zero_smul K _
  choose c hc0 hc using hc
  refine ⟨∑ i, (σ i : K) • (Pi.single i 1 - c i), Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ ?_, fun w v hv => ?_⟩
  · rw [VectorConfiguration.mem_dependences]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hc i]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul, sub_self]
  · have key : ∀ i, ∑ j, (Pi.single i 1 - c i : ι → K) j * w j = l i v + w i := by
      intro i
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]
      have h3 : l i v = ∑ j, c i j * l j v := by
        conv_lhs => rw [hc i]
        simp [LinearMap.sum_apply]
      have h4 : l i v + ∑ j, c i j * w j = 0 := by
        rw [h3, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← mul_add]
        by_cases hj : j ∈ J
        · rw [hv j ((mem_iff_isWall hs h1 hJ h2).1 hj), mul_zero]
        · rw [hc0 i j hj, zero_mul]
      linear_combination -h4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, key]

/-- After a translation of the hyperplanes `ker (l i)` in general position with respect to `g`,
there is a simplicial region without the wall `g` such that the translated walls meet in a point
that lies, for every `i`, on the same side of the translated hyperplane as the region. -/
private theorem exists_region_of_translation (hs : IsSimpleFamily K l) {w : ι → K} {u : V}
    (hu : ∀ v : V, ∀ s : K, (∀ i, i ≠ g → l i u + w i = 0 → l i v + s * w i = 0) → v = s • u)
    (hg : l g u + w g ≠ 0) :
    ∃ σ, IsSimplicialRegion l σ ∧ ¬IsWall l σ g ∧ ∃ v : V,
      (∀ j, IsWall l σ j → l j v + w j = 0) ∧ ∀ i, 0 ≤ (σ i : K) * (l i v + w i) := by
  classical
  -- the translated hyperplanes as linear hyperplanes in one more dimension
  let L : ι → V × K →ₗ[K] K := fun i => (l i).coprod (w i • LinearMap.id)
  have hL : ∀ i y, L i y = l i y.1 + y.2 * w i := fun i y => by
    simp [L, mul_comm]
  have hker : ∀ y : V × K, (∀ i, L i (u, 1) = 0 → i ≠ g → L i y = 0) → y = y.2 • (u, (1 : K)) := by
    rintro ⟨v, s⟩ hy
    have h1 := hu v s fun i hi h => by
      have := hy i (by rw [hL]; simpa using h) hi
      rwa [hL] at this
    simp [h1]
  have hLg : L g (u, 1) ≠ 0 := by rw [hL]; simpa using hg
  have hLk : HasTrivialKernel L := by
    intro y hy
    have h1 := hker y fun i _ _ => hy i
    have h2 := hy g
    rw [h1, map_smul, smul_eq_mul] at h2
    rw [h1, (mul_eq_zero.1 h2).resolve_right hLg, zero_smul]
  have hray : IsRayVector L (u, 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun y hy => ⟨y.2, hker y fun i hi _ => ?_⟩⟩
    exact hy i hi
  obtain ⟨n, hn⟩ : ∃ n, finrank K V = n := ⟨_, rfl⟩
  have hn' : finrank K (V × K) = n + 1 := by rw [finrank_prod, finrank_self, hn]
  have hsnd : LinearMap.snd K V K ≠ 0 := fun h => one_ne_zero (LinearMap.congr_fun h ((0 : V), 1))
  -- the form `L g` or its negative is positive on some vertex
  obtain ⟨ψ, hψ0, hψ⟩ : ∃ ψ : V × K →ₗ[K] K, 0 < ψ (u, 1) ∧ ∀ y, ψ y ≠ 0 → L g y ≠ 0 := by
    rcases hLg.lt_or_gt with h | h
    · exact ⟨-L g, neg_pos.2 h, fun y hy => neg_ne_zero.1 hy⟩
    · exact ⟨L g, h, fun y hy => hy⟩
  obtain ⟨p, r, -, hp1, hr, hmax, -, hsign, hwall⟩ := exists_top_simplicialCone hn' hLk hsnd ψ
  have hp2 : p.2 = 1 := hp1
  have hgp : l g p.1 + w g ≠ 0 := by
    have h1 := hψ p (hψ0.trans_le (hmax _ hray rfl)).ne'
    rwa [hL, hp2, one_mul] at h1
  have hLp : ∀ i, L i p = l i p.1 + w i := fun i => by rw [hL, hp2, one_mul]
  have hLr : ∀ i k, L i (r k) = l i (r k).1 := fun i k => by
    rw [hL, show (r k).2 = 0 from hr k, zero_mul, add_zero]
  have hb : IsSimplicialCone l fun k => (r k).1 := by
    refine ⟨fun i => (hsign i).imp (fun h k => hLr i k ▸ h.2 k) fun h k => hLr i k ▸ h.2 k,
      fun k => ?_⟩
    obtain ⟨i, -, hik, h1⟩ := hwall k
    exact ⟨i, hLr i k ▸ hik, fun m hm => hLr i m ▸ h1 m hm⟩
  have hκ : Fintype.card (Fin n) = finrank K V := by rw [Fintype.card_fin, hn]
  have h0 : ∀ i, l i ≠ 0 := fun i => (hs i).1
  have hbs := hb.exists_eq_sum hκ
  have hw : ∀ j, IsWall l (coneSigns l fun k => (r k).1) j → l j p.1 + w j = 0 := by
    intro j hj
    obtain ⟨k, hk⟩ := (hb.isWall_iff hκ h0).1 hj
    obtain ⟨i, hip, hik, h1⟩ := hwall k
    have h2 : l j ∈ Submodule.span K {l i} :=
      mem_span_singleton_of_forall hbs (k := k) (hLr i k ▸ hik) (fun m hm => hLr i m ▸ h1 m hm) hk
    have h3 : j = i := by
      by_contra hij
      exact (hs i).2 j hij h2
    rw [h3, ← hLp, hip]
  refine ⟨_, hb.isSimplicialRegion hκ h0, fun h => hgp (hw g h), p.1, hw, fun i => ?_⟩
  obtain ⟨k, hk⟩ := exists_apply_ne_zero hbs (h0 i)
  have hsum : l i (∑ k, (r k).1) = ∑ k, l i (r k).1 := map_sum _ _ _
  rw [← hLp, coneSigns]
  rcases hsign i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos, SignType.coe_one, one_mul]
    · exact h1
    · rw [hsum]
      have h3 : ∀ k, 0 ≤ l i (r k).1 := fun k => hLr i k ▸ h2 k
      exact Finset.sum_pos' (fun k _ => h3 k) ⟨k, Finset.mem_univ k, (h3 k).lt_of_ne' hk⟩
  · rw [sign_neg, SignType.coe_neg_one, neg_one_mul, neg_nonneg]
    · exact h1
    · rw [hsum]
      have h3 : ∀ k, l i (r k).1 ≤ 0 := fun k => hLr i k ▸ h2 k
      exact Finset.sum_neg' (fun k _ => h3 k) ⟨k, Finset.mem_univ k, (h3 k).lt_of_ne hk⟩

omit [Fintype ι] in
private theorem exists_pos_lt [Finite ι] {f : ι → K} (h : ∀ i, 0 < f i) :
    ∃ δ, 0 < δ ∧ ∀ i, δ < f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i / 2, half_pos (h i), fun j => (half_lt_self (h i)).trans_le (hi j)⟩

omit [FiniteDimensional K V] [Fintype ι] in
private theorem signed_nonneg_aux {s : SignType} (hs : s ≠ 0) {N ε : K} (hε : N ≠ 0 → |ε| < |N|)
    (h : 0 ≤ (s : K) * (N + ε)) : 0 ≤ (s : K) * N := by
  by_cases hN : N = 0
  · rw [hN, mul_zero]
  have h1 := hε hN
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · rw [SignType.coe_neg_one, neg_one_mul, neg_nonneg] at h ⊢
    by_contra! h2
    rw [abs_of_pos h2] at h1
    linarith [neg_abs_le ε]
  · exact absurd rfl hs
  · rw [SignType.coe_one, one_mul] at h ⊢
    by_contra! h2
    rw [abs_of_neg h2] at h1
    linarith [le_abs_self ε]

/-- **Shannon's theorem, second part**: let the `n` hyperplanes of the forms `l i` be different, and
let already the hyperplanes different from that of `l g` have only the origin in common. Then there
are at least `2 (n - d)` simplicial regions that do not have the hyperplane of `l g` as a wall,
where `d` is the dimension of the space (compare G. M. Ziegler, *Lectures on Polytopes*, p. 208). -/
theorem two_mul_sub_le_ncard_not_isWall (hs : IsSimpleFamily K l)
    (hg : ∀ x, (∀ i, i ≠ g → l i x = 0) → x = 0) :
    2 * (Fintype.card ι - finrank K V) ≤
      {σ | IsSimplicialRegion l σ ∧ ¬IsWall l σ g}.ncard := by
  classical
  have hl : HasTrivialKernel l := fun x hx => hg x fun i _ => hx i
  set T := {σ | IsSimplicialRegion l σ ∧ ¬IsWall l σ g} with hT
  rw [ncard_eq_two_mul (g := g) (S := T) (fun σ h => ⟨h.1.neg, fun h' => h.2 (isWall_neg_iff.1 h')⟩)
    fun σ h => ne_zero_of_mem_regions h.1.1 g]
  refine Nat.mul_le_mul_left 2 ?_
  have hD : Fintype.card ι - finrank K V = finrank K (VectorConfiguration.dependences K l) := by
    have h1 := VectorConfiguration.finrank_dependences_add (K := K) l
    rw [hl.span_eq_top, finrank_top, Subspace.dual_finrank_eq] at h1
    omega
  rw [hD]
  choose! X hXD hX using fun σ (hσ : σ ∈ T) => hσ.1.exists_dependence hs
  refine finrank_le_ncard_of_forall (toFinite _) (x := X) (fun σ hσ => hXD σ hσ.1) ?_
  rintro f ⟨c, hcD, hc⟩
  -- the numbers by which the hyperplanes are translated
  let w : ι → K := fun i => f (Pi.single i 1)
  have hf : ∀ x : ι → K, f x = ∑ i, x i * w i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  have hw : ∀ v : V, ¬∀ i, l i v + w i = 0 := by
    intro v hv
    rw [hf] at hc
    refine hc ?_
    have h1 := LinearMap.congr_fun (VectorConfiguration.mem_dependences.1 hcD) v
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at h1
    rw [← neg_eq_zero, ← h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    linear_combination -(c i) * hv i
  -- it is enough to find a region with a value different from zero in `T`
  suffices h : ∃ σ ∈ T, f (X σ) ≠ 0 ∧ f (X (-σ)) ≠ 0 by
    obtain ⟨σ, hσ, h1, h2⟩ := h
    rcases SignType.trichotomy (σ g) with h3 | h3 | h3
    · exact ⟨-σ, ⟨⟨hσ.1.neg, fun h' => hσ.2 (isWall_neg_iff.1 h')⟩, by
        rw [Pi.neg_apply, h3, neg_neg]⟩, h2⟩
    · exact absurd h3 (ne_zero_of_mem_regions hσ.1.1 g)
    · exact ⟨σ, ⟨hσ, h3⟩, h1⟩
  -- a point in which translated hyperplanes different from that of `g` meet
  obtain ⟨u, hu⟩ : ∃ u : V, ∀ v : V, ∀ s : K,
      (∀ i, i ≠ g → l i u + w i = 0 → l i v + s * w i = 0) → v = s • u := by
    obtain ⟨B, hBg, -, hBspan, hBli⟩ := exists_linearIndepOn_extension (K := K) (v := l)
      (s := ∅) (t := {i | i ≠ g}) (linearIndepOn_empty K l) (empty_subset _)
    obtain ⟨u, hu⟩ := exists_dual_vectors hBli fun j => -(w j)
    refine ⟨u, fun v s hv => ?_⟩
    rw [← sub_eq_zero]
    refine hg _ fun i hi => ?_
    have h1 : l i ∈ Submodule.span K (l '' B) := hBspan (mem_image_of_mem l hi)
    have h2 : ∀ f' ∈ Submodule.span K (l '' B), f' (v - s • u) = 0 := by
      intro f' hf'
      induction hf' using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨j, hj, rfl⟩ := h
        have h3 : l j u = -(w j) := hu ⟨j, hj⟩
        have h4 := hv j (hBg hj) (by rw [h3, neg_add_cancel])
        rw [map_sub, map_smul, h3, smul_eq_mul]
        linear_combination h4
      | zero => rfl
      | add _ _ _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
      | smul a _ _ h => rw [LinearMap.smul_apply, h, smul_zero]
    exact h2 _ h1
  -- the numbers that belong to the regions
  have hv : ∀ σ : T, ∃ N : K, ∀ v : V, (∀ j, IsWall l σ.1 j → l j v + w j = 0) →
      l g v + w g = N := by
    rintro ⟨σ, hσ⟩
    by_cases h : ∃ v : V, ∀ j, IsWall l σ j → l j v + w j = 0
    · obtain ⟨v, hv⟩ := h
      refine ⟨l g v + w g, fun v' hv' => ?_⟩
      obtain ⟨h1, J, hJ, h2⟩ := hσ.1
      have h3 := eq_zero_of_forall h1 h2 (z := v' - v) (fun j hj => by
        have hj' := (mem_iff_isWall hs h1 hJ h2).1 hj
        rw [map_sub]
        linear_combination hv' j hj' - hv j hj') g
      rw [map_sub] at h3
      linear_combination h3
    · exact ⟨0, fun v hv => absurd ⟨v, hv⟩ h⟩
  choose N hN using hv
  obtain ⟨δ, hδ, hδN⟩ := exists_pos_lt (f := fun σ : T => if N σ = 0 then 1 else |N σ|)
    fun σ => by
      split_ifs with h
      exacts [one_pos, abs_pos.2 h]
  obtain ⟨ε, hε, hεδ, hεu⟩ : ∃ ε : K, 0 < ε ∧ ε ≤ δ ∧ l g u + w g + ε ≠ 0 := by
    by_cases h : l g u + w g + δ = 0
    · refine ⟨δ / 2, half_pos hδ, (half_le_self hδ.le), fun h' => ?_⟩
      have : δ / 2 = 0 := by linear_combination h - h'
      exact (half_pos hδ).ne' this
    · exact ⟨δ, hδ, le_rfl, h⟩
  obtain ⟨σ, hσ, hσg, v, hv, hvs⟩ := exists_region_of_translation (g := g) hs
    (w := w + Pi.single g ε) (u := u) (fun v s h => hu v s fun i hi h' => by
      simpa [Pi.single_eq_of_ne hi] using h i hi (by simpa [Pi.single_eq_of_ne hi] using h'))
    (by simpa [← add_assoc] using hεu)
  have hv' : ∀ j, IsWall l σ j → l j v + w j = 0 := fun j hj => by
    have h1 := hv j hj
    have hjg : j ≠ g := fun h => hσg (h ▸ hj)
    simpa [Pi.single_eq_of_ne hjg] using h1
  have hσT : σ ∈ T := ⟨hσ, hσg⟩
  have hσ0 := ne_zero_of_mem_regions hσ.1
  have hpos : ∀ i, 0 ≤ (σ i : K) * (l i v + w i) := by
    intro i
    by_cases hi : i = g
    · subst hi
      have h1 := hvs i
      rw [Pi.add_apply, Pi.single_eq_same, ← add_assoc, hN ⟨σ, hσT⟩ v hv'] at h1
      rw [hN ⟨σ, hσT⟩ v hv']
      refine signed_nonneg_aux (hσ0 i) (fun hN0 => ?_) h1
      have h2 := hδN ⟨σ, hσT⟩
      rw [ite_eq_right hN0] at h2
      rw [abs_of_pos hε]
      exact hεδ.trans_lt h2
    · simpa [Pi.single_eq_of_ne hi] using hvs i
  have hsum : 0 < ∑ i, (σ i : K) * (l i v + w i) := by
    refine (Finset.sum_nonneg fun i _ => hpos i).lt_of_ne' fun h => hw v fun i => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpos i).1 h i (Finset.mem_univ i)
    refine (mul_eq_zero.1 h1).resolve_left ?_
    rcases SignType.trichotomy (σ i) with h2 | h2 | h2
    · rw [h2, SignType.coe_neg_one]
      exact neg_ne_zero.2 one_ne_zero
    · exact absurd h2 (hσ0 i)
    · rw [h2, SignType.coe_one]
      exact one_ne_zero
  refine ⟨σ, hσT, ?_, ?_⟩
  · rw [hf, hX σ hσT w v hv']
    exact hsum.ne'
  · rw [hf, hX (-σ) ⟨hσ.neg, fun h' => hσg (isWall_neg_iff.1 h')⟩ w v fun j hj =>
      hv' j (isWall_neg_iff.1 hj)]
    have h1 : ∀ i, (((-σ) i : SignType) : K) * (l i v + w i) =
        -((σ i : K) * (l i v + w i)) := fun i => by
      rw [Pi.neg_apply, SignType.coe_neg, neg_mul]
    simp only [h1, Finset.sum_neg_distrib]
    exact neg_ne_zero.2 hsum.ne'

/-- **Shannon's theorem.** An arrangement of `n` different hyperplanes that have only the origin in
common has at least `2 n` simplicial regions (R. W. Shannon; see G. M. Ziegler, *Lectures on
Polytopes*, p. 208). -/
theorem two_mul_card_le_ncard_isSimplicialRegion (hs : IsSimpleFamily K l)
    (hl : HasTrivialKernel l) : 2 * Fintype.card ι ≤ {σ | IsSimplicialRegion l σ}.ncard := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨g₀⟩⟩
  · simp
  have h0 : ∀ i, l i ≠ 0 := fun i => (hs i).1
  by_cases h : ∃ g, ∀ x, (∀ i, i ≠ g → l i x = 0) → x = 0
  · obtain ⟨g, hg⟩ := h
    have h1 := two_mul_finrank_le_ncard_isWall hl h0 g
    have h2 := two_mul_sub_le_ncard_not_isWall hs hg
    have h3 : {σ | IsSimplicialRegion l σ} = {σ | IsSimplicialRegion l σ ∧ IsWall l σ g} ∪
        {σ | IsSimplicialRegion l σ ∧ ¬IsWall l σ g} := by
      ext σ
      simp only [mem_ofPred_eq, mem_union]
      tauto
    have h4 : Disjoint {σ | IsSimplicialRegion l σ ∧ IsWall l σ g}
        {σ | IsSimplicialRegion l σ ∧ ¬IsWall l σ g} :=
      disjoint_left.2 fun σ h h' => h'.2 h.2
    rw [h3, ncard_union_eq h4 (toFinite _) (toFinite _)]
    omega
  · push Not at h
    choose z hz hz0 using h
    have hzg : ∀ g, l g (z g) ≠ 0 := fun g hg =>
      hz0 g (hl _ fun i => if hi : i = g then hi ▸ hg else hz g i hi)
    have hli : LinearIndependent K l := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 := LinearMap.congr_fun hc (z i)
      rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
        rw [LinearMap.smul_apply, hz i j hj, smul_zero])
        (fun h => absurd (Finset.mem_univ i) h), LinearMap.smul_apply, LinearMap.zero_apply] at h1
      exact (smul_eq_zero.1 h1).resolve_right (hzg i)
    have h1 := hli.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq] at h1
    refine (Nat.mul_le_mul_left 2 h1).trans ((two_mul_finrank_le_ncard_isWall hl h0 g₀).trans ?_)
    exact ncard_le_ncard (fun σ h => h.1) (toFinite _)

end NoWall

end TopComb.AffineArrangement
