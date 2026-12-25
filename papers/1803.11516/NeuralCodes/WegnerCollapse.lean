module

public import NeuralCodes.Approx
public import TopComb.Connectivity.GlueComplex
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Collapses of nerves of convex sets

A finite simplicial complex is *`d`-collapsible* if elementary `d`-collapses
(`NeuralCodes.ElemDCollapse`) reduce it to the void complex, and *`d`-Leray* if the reduced homology
of each of its induced subcomplexes vanishes in all degrees at least `d`. This file proves the
theorems of G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975),
317–321, as quoted in M. Tancer, *Intersection patterns of convex sets via simplicial complexes: a
survey* (2011, arXiv:1102.0417), Section 2.

## Main results

* `NeuralCodes.dCollapsible_nerveSets`: the nerve of finitely many convex sets in `ℝ^d` is
  `d`-collapsible.
* `NeuralCodes.DCollapsible.isLeray`: `d`-collapsible complexes are `d`-Leray.
* `NeuralCodes.isLeray_nerveSets`: the nerve of finitely many convex sets in `ℝ^d` is `d`-Leray.

The faces of the complexes here are nonempty and `d` is positive. The convex sets are arbitrary: the
sets are first replaced by the convex hulls of finitely many points, one point in each nonempty
intersection, and then by polytopes in general position with the same nerve, to which the sweep of
`NeuralCodes.HalfSpaces.exists_sweep_vertex` applies.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset
open TopComb.Nerve (Poly)
open scoped Topology

namespace NeuralCodes

/-! ### Collapses to the void complex -/

section DCollapsible

variable {ι : Type*} [DecidableEq ι]

/-- One elementary `d`-collapse. -/
def DStep (d : ℕ) (K K' : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  ∃ σ τ, ElemDCollapse d K K' σ τ

/-- A complex is `d`-collapsible if a sequence of elementary `d`-collapses ends with the void
complex. -/
def DCollapsible (d : ℕ) (K : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen (DStep d) K ⊥

theorem dCollapsible_simplex {d : ℕ} (hd : 0 < d) (τ : Finset ι) :
    DCollapsible d (simplex τ) := by
  induction τ using Finset.induction_on with
  | empty =>
    have h : simplex (∅ : Finset ι) = ⊥ := by
      refine SetLike.ext fun ρ => ?_
      rw [mem_simplex]
      exact ⟨fun h => absurd (subset_empty.mp h.2) h.1.ne_empty,
        fun h => absurd h (Set.notMem_empty ρ)⟩
    rw [h]
    exact Relation.ReflTransGen.refl
  | insert v τ hv ih =>
    refine Relation.ReflTransGen.head ⟨{v}, insert v τ, ?_, ?_, ?_, ?_⟩ ih
    · exact mem_simplex.mpr ⟨singleton_nonempty v, by simp⟩
    · rwa [card_singleton]
    · exact isUniqueFacet_of (mem_simplex.mpr ⟨insert_nonempty v τ, subset_rfl⟩) (by simp)
        fun ω hω _ => (mem_simplex.mp hω).2
    · refine SetLike.ext fun ρ => ?_
      rw [mem_deletion, mem_simplex, mem_simplex, singleton_subset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans (subset_insert v τ)⟩, fun h => hv (h2 h)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (subset_insert_iff_of_notMem h3).mp h2⟩

/-- The subcomplex of `K` induced on the vertex set `W`. -/
def induced (K : _root_.PreAbstractSimplicialComplex ι) (W : Finset ι) :
    _root_.PreAbstractSimplicialComplex ι :=
  K ⊓ simplex W

omit [DecidableEq ι] in
theorem mem_induced {K : _root_.PreAbstractSimplicialComplex ι} {W ρ : Finset ι} :
    ρ ∈ induced K W ↔ ρ ∈ K ∧ ρ ⊆ W := by
  rw [induced, mem_inf, mem_simplex]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (K.isRelLowerSet_faces h.1).1, h.2⟩⟩

/-- An elementary `d`-collapse induces an elementary `d`-collapse or the identity on each induced
subcomplex. -/
theorem DStep.induced [Finite ι] {d : ℕ} {K K' : _root_.PreAbstractSimplicialComplex ι}
    (h : DStep d K K') (W : Finset ι) :
    DStep d (induced K W) (NeuralCodes.induced K' W) ∨
      NeuralCodes.induced K' W = NeuralCodes.induced K W := by
  obtain ⟨σ, τ, hσ, hcard, hu, rfl⟩ := h
  have hτ := hu.1.1
  have hσne := (K.isRelLowerSet_faces hσ).1
  by_cases hW : σ ⊆ W
  · refine Or.inl ⟨σ, τ ∩ W, mem_induced.mpr ⟨hσ, hW⟩, hcard, ?_, ?_⟩
    · refine isUniqueFacet_of (mem_induced.mpr ⟨?_, inter_subset_right⟩)
        (subset_inter hu.2.1 hW) fun ω hω hσω => ?_
      · exact (K.isRelLowerSet_faces hτ).2 inter_subset_left
          (hσne.mono (subset_inter hu.2.1 hW))
      · exact subset_inter (hu.subset (mem_induced.mp hω).1 hσω) (mem_induced.mp hω).2
    · refine SetLike.ext fun ρ => ?_
      rw [mem_induced, mem_deletion, mem_deletion, mem_induced]
      tauto
  · refine Or.inr (SetLike.ext fun ρ => ?_)
    rw [mem_induced, mem_deletion, mem_induced]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hW (h'.trans h.2)⟩, h.2⟩⟩

/-- Induced subcomplexes of `d`-collapsible complexes are `d`-collapsible. -/
theorem DCollapsible.induced [Finite ι] {d : ℕ} {K : _root_.PreAbstractSimplicialComplex ι}
    (h : DCollapsible d K) (W : Finset ι) : DCollapsible d (NeuralCodes.induced K W) := by
  have h0 : NeuralCodes.induced (⊥ : _root_.PreAbstractSimplicialComplex ι) W = ⊥ := bot_inf_eq _
  unfold DCollapsible at h ⊢
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [h0]
  | head hstep _ ih =>
    rcases hstep.induced W with h | h
    · exact Relation.ReflTransGen.head h ih
    · rwa [← h]

end DCollapsible

/-! ### Nerves of polytopes in general position -/

section Sweep

variable {m n : ℕ} {ι : Type*} [Fintype ι] {A : HalfSpaces m n ι}

/-- The sweep: for `m > 0` the nerve of the regions cut by a sublevel set of a generic functional
is `m`-collapsible. -/
theorem dCollapsible_sublevelNerve (hm : 0 < m) (hGP : A.GP)
    (hb : Bornology.IsBounded (A.region ∅)) {f : E m} (hf : A.Generic f) :
    ∀ (k : ℕ) (t : ℝ), (A.sublevelNerve f t).faces.ncard ≤ k →
      DCollapsible m (A.sublevelNerve f t) := by
  classical
  intro k
  induction k with
  | zero =>
    intro t hk
    have h := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hk)
    have h' : A.sublevelNerve f t = ⊥ := by
      refine SetLike.ext fun ν => ⟨fun hν => ?_, fun hν => absurd hν (Set.notMem_empty ν)⟩
      exact absurd (show ν ∈ (A.sublevelNerve f t).faces from hν) (by rw [h]; simp)
    rw [h']
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro t hk
    rcases (A.sublevelNerve f t).faces.eq_empty_or_nonempty with he | hne
    · exact ih t (by rw [he, Set.ncard_empty]; omega)
    obtain ⟨x₀, -, ht, -, hστ, hτne, hντ, -, t₁, -, hdel⟩ :=
      HalfSpaces.exists_sweep_vertex hGP hb hf hne
    set F := (A.sublevelNerve f t).faces with hF
    set σ := A.owners x₀ with hσdef
    set τ := A.inside x₀ with hτdef
    have hτR : x₀ ∈ A.region τ :=
      (HalfSpaces.mem_region_iff hτne).mpr fun i hi => HalfSpaces.mem_inside.mp hi
    have hmemF : ∀ ν, ν.Nonempty → ν ⊆ τ → ν ∈ F := fun ν hne' hντ' =>
      HalfSpaces.mem_sublevelNerve.mpr ⟨hne', x₀, HalfSpaces.region_antitone hντ' hτR, ht⟩
    by_cases hσe : σ = ∅
    · -- every face lies in `τ`: the nerve is the simplex on `τ`
      have hsimp : A.sublevelNerve f t = simplex τ := by
        refine SetLike.ext fun ν => ?_
        rw [mem_simplex]
        constructor
        · intro hν
          exact ⟨(HalfSpaces.mem_sublevelNerve.mp hν).1,
            hντ ν hν (hσe ▸ Finset.empty_subset ν)⟩
        · rintro ⟨hne', hsub⟩
          exact hmemF ν hne' hsub
      rw [hsimp]
      exact dCollapsible_simplex hm τ
    have hσF : σ ∈ F := hmemF σ (Finset.nonempty_iff_ne_empty.mpr hσe) hστ
    have hcard : (A.sublevelNerve f t₁).faces.ncard ≤ k := by
      have hsub : (A.sublevelNerve f t₁).faces ⊂ F := by
        rw [← hdel]
        refine ⟨fun ν hν => (mem_deletion.mp hν).1, fun h => ?_⟩
        exact (mem_deletion.mp (h hσF)).2 subset_rfl
      have := Set.ncard_lt_ncard hsub (Set.toFinite _)
      omega
    refine Relation.ReflTransGen.head ⟨σ, τ, hσF, HalfSpaces.card_owners_le hGP x₀,
      isUniqueFacet_of (hmemF τ hτne le_rfl) hστ fun ω hω hσω => hντ ω hω hσω, rfl⟩ ?_
    rw [hdel]
    exact ih _ hcard

/-- The nerve of finitely many polytopes in general position in a polytope of `ℝ^m`, `m > 0`, is
`m`-collapsible. -/
theorem dCollapsible_nerve (hm : 0 < m) (hGP : A.GP) (hb : Bornology.IsBounded (A.region ∅)) :
    DCollapsible m A.nerve := by
  obtain ⟨f, hf⟩ := A.exists_generic
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  rw [A.nerve_eq_sublevelNerve hr f]
  exact dCollapsible_sublevelNerve hm hGP hb hf _ _ le_rfl

end Sweep

/-! ### Nerves of convex sets -/

/-- Finitely many closed half-spaces without a common point in the compact set `K`: for small
`δ > 0` the half-spaces enlarged by `δ` have no common point in `K`. -/
theorem eventually_forall_exists_lt {m : ℕ} {ι : Type*} (S : Finset ι) (a : ι → E m) (b : ι → ℝ)
    {K : Set (E m)} (hK : IsCompact K) (h : ∀ y ∈ K, ∃ i ∈ S, b i < inner ℝ (a i) y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ K, ∃ i ∈ S, b i + δ < inner ℝ (a i) y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  let g : E m → ℝ := fun y => ∑ i ∈ S, max 0 (inner ℝ (a i) y - b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    continuous_const.max ((continuous_const.inner continuous_id).sub continuous_const)
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
  have hpos : 0 < g y₀ := by
    obtain ⟨i, hi, hlt⟩ := h y₀ hy₀
    refine lt_of_lt_of_le (lt_max_of_lt_right (sub_pos.mpr hlt) :
      0 < max 0 (inner ℝ (a i) y₀ - b i)) ?_
    exact Finset.single_le_sum (f := fun i => max 0 (inner ℝ (a i) y₀ - b i))
      (fun i _ => le_max_left _ _) hi
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (S.card : ℝ) * δ < g y₀ := by
    have hc : Continuous fun δ : ℝ => (S.card : ℝ) * δ := by fun_prop
    exact hc.tendsto' 0 0 (by simp) |>.eventually (eventually_lt_nhds hpos)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hδ hδ0 y hy
  by_contra hcon
  push Not at hcon
  have h1 : g y ≤ ∑ _i ∈ S, δ := Finset.sum_le_sum fun i hi =>
    max_le (le_of_lt hδ0) (by linarith [hcon i hi])
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact absurd ((hmin hy).trans h1) (not_le.mpr hδ)

/-- **Wegner's theorem** (G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch.
Math. 26 (1975); quoted in arXiv:1102.0417, Section 2). The nerve of finitely many convex sets in
`ℝ^d`, `d > 0`, is `d`-collapsible. -/
theorem dCollapsible_nerveSets {m n : ℕ} (hm : 0 < m) (W : Fin n → Set (E m))
    (hconv : ∀ i, Convex ℝ (W i)) : DCollapsible m (nerveSets W) := by
  classical
  -- a point of each face of the nerve
  have hp : ∀ ν : Finset (Fin n), ∃ p : E m, (⋂ i ∈ ν, W i).Nonempty → ∀ i ∈ ν, p ∈ W i := by
    intro ν
    by_cases hν : (⋂ i ∈ ν, W i).Nonempty
    · obtain ⟨p, hp⟩ := hν
      exact ⟨p, fun _ i hi => Set.mem_iInter₂.mp hp i hi⟩
    · exact ⟨0, fun h => absurd h hν⟩
  choose p hp using hp
  let V : Fin n → Finset (E m) := fun i =>
    (univ.filter fun ν : Finset (Fin n) => (⋂ i ∈ ν, W i).Nonempty ∧ i ∈ ν).image p
  have hVW : ∀ i, convexHull ℝ (V i : Set (E m)) ⊆ W i := by
    intro i
    refine convexHull_min (fun v hv => ?_) (hconv i)
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    obtain ⟨-, hν1, hν2⟩ := Finset.mem_filter.mp hν
    exact hp ν hν1 i hν2
  have hpV : ∀ ν : Finset (Fin n), (⋂ i ∈ ν, W i).Nonempty → ∀ i ∈ ν,
      p ν ∈ convexHull ℝ (V i : Set (E m)) := fun ν hν i hi =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p
      (Finset.mem_filter.mpr ⟨mem_univ _, hν, hi⟩)))
  choose r a c _ hac using fun i => exists_halfSpaces_convexHull hm (V i)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ ν, ‖p ν‖ ≤ R :=
    ⟨∑ ν, ‖p ν‖, fun ν => Finset.single_le_sum (f := fun ν => ‖p ν‖)
      (fun _ _ => norm_nonneg _) (mem_univ ν)⟩
  -- the half-spaces of a cube and of the hulls
  let A : HalfSpaces m n ((Fin m × Bool) ⊕ ((i : Fin n) × Fin (r i))) :=
    { a := Sum.elim (fun q => (if q.2 then (1 : ℝ) else -1) • EuclideanSpace.single q.1 1)
        fun q => a q.1 q.2
      b := Sum.elim (fun _ => R) fun q => c q.1 q.2
      o := Sum.elim (fun _ => none) fun q => some q.1 }
  have hcube : ∀ (y : E m) (q : Fin m × Bool), inner ℝ (A.a (.inl q)) y =
      if q.2 then y q.1 else -y q.1 := by
    rintro y ⟨j, b⟩
    cases b <;> simp [A, EuclideanSpace.inner_single_left]
  have hslack : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ν : Finset (Fin n), ¬ (⋂ i ∈ ν, W i).Nonempty →
      ∀ y ∈ cube (0 : E m) (R + 1), ∃ h, A.Rel ν h ∧ A.b h + δ < inner ℝ (A.a h) y := by
    refine Filter.eventually_all.mpr fun ν => Filter.eventually_imp_distrib_left.mpr fun hν => ?_
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR ∅)
    refine (eventually_forall_exists_lt (univ.filter (A.Rel ν)) A.a A.b
      (isCompact_cube (0 : E m) (by linarith : (0 : ℝ) ≤ R + 1)) fun y _ => ?_).mono
      fun δ h y hy => by
        obtain ⟨i, hi, hlt⟩ := h y hy
        exact ⟨i, (Finset.mem_filter.mp hi).2, hlt⟩
    by_contra hcon
    push Not at hcon
    refine hν ⟨y, Set.mem_iInter₂.mpr fun i hi => hVW i ?_⟩
    rw [hac i]
    exact fun k => hcon (.inr ⟨i, k⟩) (Finset.mem_filter.mpr ⟨mem_univ _, fun j hj => by
      obtain rfl : i = j := by simpa [A] using hj
      exact hi⟩)
  obtain ⟨δ, ⟨hδ, hδ1⟩, hδ0⟩ := ((hslack.and ((eventually_lt_nhds
    (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨b', hb', hGP⟩ := (A.withOffsets fun h => A.b h + δ).exists_offsets_gp
    (show (0 : ℝ) < δ from hδ0)
  let A' := A.withOffsets b'
  have hb1 : ∀ h, A.b h ≤ b' h := fun h => by
    have := (hb' h).1
    simp only [HalfSpaces.withOffsets] at this
    linarith
  have hb2 : ∀ h, b' h ≤ A.b h + δ := fun h => (hb' h).2
  have hbox : A'.region ∅ ⊆ cube (0 : E m) (R + 1) := by
    intro y hy j
    have hrel : ∀ b, A'.Rel ∅ (.inl (j, b)) := fun b i hi => by cases hi
    have h1 := (hy (.inl (j, true)) (hrel _)).trans (hb2 _)
    have h2 := (hy (.inl (j, false)) (hrel _)).trans (hb2 _)
    change inner ℝ (A.a (.inl (j, true))) y ≤ _ at h1
    change inner ℝ (A.a (.inl (j, false))) y ≤ _ at h2
    rw [hcube] at h1 h2
    simp only [A, Sum.elim_inl, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have h3 : (0 : E m) j = 0 := rfl
    rw [h3, sub_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnerve : A'.nerve = nerveSets W := by
    refine SetLike.ext fun ν => ?_
    change ν.Nonempty ∧ (A'.region ν).Nonempty ↔ ν.Nonempty ∧ (⋂ i ∈ ν, W i).Nonempty
    refine and_congr_right fun _ => ⟨fun ⟨y, hy⟩ => ?_, fun hν => ⟨p ν, fun h hh => ?_⟩⟩
    · by_contra hcon
      obtain ⟨h, hrel, hlt⟩ := hδ ν hcon y
        (hbox (HalfSpaces.region_subset_region_empty (A := A') ν hy))
      exact absurd ((hy h hrel).trans (hb2 h)) (not_le.mpr hlt)
    · refine le_trans ?_ (hb1 h)
      change inner ℝ (A.a h) (p ν) ≤ A.b h
      rcases h with ⟨j, b⟩ | ⟨i, k⟩
      · rw [hcube]
        have h1 : |p ν j| ≤ R := by
          have := PiLp.norm_apply_le (p ν) j
          rw [Real.norm_eq_abs] at this
          exact this.trans (hR ν)
        cases b
        · simpa [A] using (neg_le_abs _).trans h1
        · simpa [A] using (le_abs_self _).trans h1
      · have h1 := hpV ν hν i (hh i rfl)
        rw [hac i] at h1
        exact h1 k
  rw [← hnerve]
  exact dCollapsible_nerve hm hGP ((isCompact_cube (0 : E m)
    (by linarith [(norm_nonneg _).trans (hR ∅)] : (0 : ℝ) ≤ R + 1)).isBounded.subset hbox)

/-! ### Homology -/

section Leray

open CategoryTheory Limits TauCeti
open scoped ContinuousMap

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- A complex is `d`-Leray over `R` if the reduced homology with coefficients `R` of each induced
subcomplex vanishes in all degrees at least `d`. -/
def IsLeray {ι : Type} (d : ℕ) (K : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  ∀ (W : Finset ι) (i : ℕ), d ≤ i →
    IsZero ((reducedSingularHomologyFunctor R i).obj (TopCat.of (Poly (induced K W))))

variable {ι : Type}

/-- If `H̃_{k+1}` of `A` and `B` and `H_k` of `A ⊓ B` vanish, then `H̃_{k+1}` of `A ⊔ B`
vanishes. -/
theorem isZero_reducedHomology_sup {A B : _root_.PreAbstractSimplicialComplex ι} {k : ℕ}
    (hA : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (Poly A))))
    (hB : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (Poly B))))
    (hAB : IsZero (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj
      (TopCat.of (Poly (A ⊓ B))))) :
    IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (Poly (A ⊔ B)))) := by
  let K : AbstractSimplicialComplex ι := ⊤
  let U : Set (Poly (A ⊔ B)) := {y | y.1 ∈ K.openSimplicialNeighborhood A}
  let V : Set (Poly (A ⊔ B)) := {y | y.1 ∈ K.openSimplicialNeighborhood B}
  have hUV : U ∩ V = {y | y.1 ∈ K.openSimplicialNeighborhood (A ⊓ B)} := by
    ext y
    exact Set.ext_iff.1 (TopComb.openSimplicialNeighborhood_inter K A B) y.1
  have hcov : U ∪ V = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    rcases y.2 with hy | hy
    · exact Or.inl (K.setOf_support_mem_subset_openSimplicialNeighborhood A hy)
    · exact Or.inr (K.setOf_support_mem_subset_openSimplicialNeighborhood B hy)
  have hU : IsOpen U := (K.isOpen_openSimplicialNeighborhood A).preimage continuous_subtype_val
  have hV : IsOpen V := (K.isOpen_openSimplicialNeighborhood B).preimage continuous_subtype_val
  have eU : U ≃ₕ Poly A := TopComb.nbhdHomotopyEquiv K le_sup_left
  have eV : V ≃ₕ Poly B := TopComb.nbhdHomotopyEquiv K le_sup_right
  have eUV : (U ∩ V : Set _) ≃ₕ Poly (A ⊓ B) :=
    (Homeomorph.setCongr hUV).toHomotopyEquiv.trans
      (TopComb.nbhdHomotopyEquiv K (inf_le_left.trans le_sup_left))
  have hA' := (hA.of_iso ((reducedSingularHomologySuccIso R k).app _).symm).of_iso
    (eU.singularHomologyIso R (k + 1))
  have hB' := (hB.of_iso ((reducedSingularHomologySuccIso R k).app _).symm).of_iso
    (eV.singularHomologyIso R (k + 1))
  have hAB' := hAB.of_iso (eUV.singularHomologyIso R k)
  have hex := TopCat.mayerVietoris_exact₃ (X := TopCat.of (Poly (A ⊔ B))) R hU hV hcov (k + 1) k
  refine IsZero.of_iso ?_ ((reducedSingularHomologySuccIso R k).app _)
  exact hex.isZero_X₂ (((biprod_isZero_iff _ _).mpr ⟨hA', hB'⟩).eq_of_src _ _)
    (hAB'.eq_of_tgt _ _)

/-- The homology of the boundary of a simplex with `m` vertices vanishes in degrees at least
`m - 1`. -/
theorem isZero_homology_simplexBoundary {σ : Finset ι} (hσ : σ.Nonempty) {k : ℕ}
    (hk : σ.card ≤ k + 1) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj
      (TopCat.of (Poly (simplexBoundary σ)))) := by
  have hc := hσ.card_pos
  rcases Nat.lt_or_ge σ.card 2 with h | h
  · have : IsEmpty (Poly (simplexBoundary σ)) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨h1, h2⟩ := mem_simplexBoundary.mp x.2
      have := card_lt_card h2
      have := h1.card_pos
      omega
    have h0 := isZero_reducedSingularHomologyFunctor_of_isEmpty R
      (TopCat.of (Poly (simplexBoundary σ))) k
    cases k with
    | zero => exact isZero_singularHomologyFunctor_zero_of_isEmpty R _
    | succ k => exact h0.of_iso ((reducedSingularHomologySuccIso R k).app _).symm
  · obtain ⟨n, hn⟩ : ∃ n, σ.card = n + 2 := ⟨σ.card - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨e⟩ := nonempty_homeomorph_simplexBoundary_sphere hn
      (PreAbstractSimplicialComplex.le_top (simplexBoundary σ))
    have h1 := isZero_reducedSingularHomologyFunctor_sphere_of_ne R
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) (k := k + 1) (by simp) (by omega)
    exact (h1.of_iso ((reducedSingularHomologySuccIso R k).app _).symm).of_iso
      (e.toHomotopyEquiv.singularHomologyIso R (k + 1))

variable [Finite ι] [DecidableEq ι]

/-- An elementary `d`-collapse does not create homology in degrees at least `d`, `d > 0`. -/
theorem DStep.isZero_reducedHomology {d : ℕ} (hd : 0 < d)
    {K K' : _root_.PreAbstractSimplicialComplex ι} (h : DStep d K K') {i : ℕ} (hi : d ≤ i)
    (hK' : IsZero ((reducedSingularHomologyFunctor R i).obj (TopCat.of (Poly K')))) :
    IsZero ((reducedSingularHomologyFunctor R i).obj (TopCat.of (Poly K))) := by
  obtain ⟨σ, τ, hσ, hcard, hu, rfl⟩ := h
  have hσne := (K.isRelLowerSet_faces hσ).1
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rcases eq_or_ne σ τ with rfl | hne
  · rw [← sup_simplex_of_isFacet hu.1]
    refine isZero_reducedHomology_sup R hK' ?_ ?_
    · have : ContractibleSpace (Poly (simplex σ)) :=
        TopComb.Nerve.contractibleSpace_poly_top_of_isCone (isCone_simplex hσne.choose_spec)
      exact (isZero_singularHomologyFunctor_of_contractibleSpace R _ (Nat.succ_ne_zero k)).of_iso
        ((reducedSingularHomologySuccIso R k).app _)
    · rw [deletion_inf_simplex hσ]
      exact isZero_homology_simplexBoundary R hσne (by omega)
  · obtain ⟨e⟩ := lemma_5_5 ⟨σ, τ, hσ, hu.2.1.ssubset_of_ne hne, hu, rfl⟩
    exact ((hK'.of_iso ((reducedSingularHomologySuccIso R k).app _).symm).of_iso
      (e.symm.singularHomologyIso R (k + 1))).of_iso ((reducedSingularHomologySuccIso R k).app _)

/-- **Wegner's theorem** (G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch.
Math. 26 (1975); quoted in arXiv:1102.0417, Section 2). For `d > 0`, a `d`-collapsible complex is
`d`-Leray, over all coefficients. -/
theorem DCollapsible.isLeray {d : ℕ} (hd : 0 < d) {K : _root_.PreAbstractSimplicialComplex ι}
    (h : DCollapsible d K) : IsLeray R d K := by
  intro W i hi
  have h' : DCollapsible d (NeuralCodes.induced K W) := h.induced W
  unfold DCollapsible at h'
  generalize NeuralCodes.induced K W = L at h' ⊢
  induction h' using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have : IsEmpty (Poly (⊥ : _root_.PreAbstractSimplicialComplex ι)) :=
      ⟨fun x => Set.notMem_empty _ x.2⟩
    exact isZero_reducedSingularHomologyFunctor_of_isEmpty R _ i
  | head hstep _ ih => exact hstep.isZero_reducedHomology R hd hi ih

/-- The nerve of finitely many convex sets in `ℝ^d`, `d > 0`, is `d`-Leray, over all
coefficients. -/
theorem isLeray_nerveSets {m n : ℕ} (hm : 0 < m) (W : Fin n → Set (E m))
    (hconv : ∀ i, Convex ℝ (W i)) : IsLeray R m (nerveSets W) :=
  (dCollapsible_nerveSets hm W hconv).isLeray R hm

end Leray

end NeuralCodes
