import TopComb.Nerve.OpenGluing
import TopComb.Spaces.QuotientJoinTopology

/-!
# Gluing along an open cover with a given partition of unity, and the pieces of a join

Topological tools for Theorem `thm:join` of the manuscript.

* `exists_homotopyEquiv_of_union_of_partition`: **the gluing lemma for two open sets**, in the form
  of the library lemma `TopComb.Nerve.exists_homotopyEquiv_of_isOpen_union`, but with a given
  partition of unity on each side in place of normality. Neither the weak realization of an
  infinite simplicial complex nor the join of two noncompact spaces is known to be normal in the
  library; both carry explicit partitions of unity (the join parameter, and a function of the
  mean and the balancing parameter).
* `nearXEquiv`, `nearYEquiv`, `nearProdEquiv`: the pieces `{t > 0}`, `{t < 1}` and `{0 < t < 1}` of
  a join `X ∗ Y` are homotopy equivalent to `X`, `Y` and `X × Y` through the projections.
* `continuousAt_mk_of_param_zero`, `continuousAt_mk_of_param_one`: continuity criteria for maps
  into a join at points of parameter `0` (compact first factor) and `1` (values of the second
  coordinate in a compact set).
-/

noncomputable section

open Set Topology Filter unitInterval AbstractSimplicialComplex TopComb TopComb.Nerve
open TopComb.Simplicial
open scoped ContinuousMap

namespace SphericalRips.JoinDec

universe u v

/-! ## Gluing with a given partition of unity -/

section Gluing

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The point of the simplex on a finite index type with given coordinates. -/
def simplexPt {ι : Type*} [Fintype ι] (t : ι → ℝ) (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1) :
    (⊤ : AbstractSimplicialComplex ι).Realization :=
  realizationMk (Finsupp.equivFunOnFinite.symm t) (Finsupp.equivFunOnFinite.symm t).support
    (Finset.nonempty_iff_ne_empty.2 fun h => by
      have h2 : t = 0 := by simpa using h
      simp [h2] at h1) h0 (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact h1) subset_rfl

/-- **The projection lemma with a given partition of unity.** The projection from the cylinder of
a finite cover to the space is a homotopy equivalence as soon as the cover has a subordinate
partition of unity (no normality is needed). -/
theorem exists_homotopyEquiv_coverProj_of_partition {ι : Type*} [Fintype ι] {U : ι → Set X}
    (ρ : ι → C(X, ℝ)) (hρ0 : ∀ i x, 0 ≤ ρ i x) (hρ1 : ∀ x, ∑ i, ρ i x = 1)
    (hρU : ∀ x i, ρ i x ≠ 0 → x ∈ U i) :
    ∃ e : coverCylinder U ≃ₕ X, e.toFun = coverProj U := by
  classical
  have hsum : ∀ t : (⊤ : AbstractSimplicialComplex ι).Realization, ∑ i, t.1 i = 1 := fun t => by
    rw [← Realization.sum_eq_one _ t, Finsupp.sum_fintype _ _ fun _ => rfl]
  have hc : ∀ i, Continuous fun z : coverCylinder U => z.1.2.1 i := fun i =>
    ((continuous_apply i).comp (continuous_realization_coe _)).comp
      (continuous_snd.comp continuous_subtype_val)
  let s : C(X, coverCylinder U) :=
    ⟨fun x => ⟨(x, simplexPt (fun i => ρ i x) (fun i => hρ0 i x) (hρ1 x)),
        fun i hi => hρU x i (Finsupp.mem_support_iff.1 hi)⟩,
      (continuous_id.prodMk (continuous_realization_of_finite_faces (Set.toFinite _)
        fun i => (ρ i).continuous)).subtype_mk _⟩
  let h : I × coverCylinder U → ι → ℝ := fun q i =>
    (1 - (q.1 : ℝ)) * q.2.1.2.1 i + (q.1 : ℝ) * ρ i q.2.1.1
  have h0 : ∀ q i, 0 ≤ h q i := fun q i =>
    add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (Realization.nonneg _ _ i))
      (mul_nonneg q.1.2.1 (hρ0 i _))
  have h1 : ∀ q, ∑ i, h q i = 1 := fun q => by
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hρ1]
    ring
  have hI : Continuous fun q : I × coverCylinder U => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun q : I × coverCylinder U => q.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hhom : (ContinuousMap.id (coverCylinder U)).Homotopic (s.comp (coverProj U)) := ⟨{
    toFun := fun q => ⟨(q.2.1.1, simplexPt (h q) (h0 q) (h1 q)), fun i hi => by
      by_contra hxi
      have h2 : q.2.1.2.1 i = 0 := Finsupp.notMem_support_iff.1 fun h' => hxi (q.2.2 i h')
      have h3 : ρ i q.2.1.1 = 0 := by_contra fun h' => hxi (hρU _ i h')
      refine Finsupp.mem_support_iff.1 hi ?_
      change h q i = 0
      simp only [h, h2, h3, mul_zero, add_zero]⟩
    continuous_toFun := (hx.prodMk (continuous_realization_of_finite_faces (Set.toFinite _)
      fun i => ((continuous_const.sub hI).mul ((hc i).comp continuous_snd)).add
        (hI.mul ((ρ i).continuous.comp hx)))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Finsupp.ext fun i => by
      change h (0, z) i = z.1.2.1 i
      simp [h])))
    map_one_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Finsupp.ext fun i => by
      change h (1, z) i = ρ i z.1.1
      simp [h]))) }⟩
  exact ⟨{ toFun := coverProj U, invFun := s, left_inv := hhom.symm, right_inv := .refl _ }, rfl⟩

/-- **The gluing lemma for finite covers with given partitions of unity.** -/
theorem exists_homotopyEquiv_of_cover_of_partition {ι : Type*} [Fintype ι] {f : C(X, Y)}
    {U : ι → Set X} {V : ι → Set Y}
    (ρ : ι → C(X, ℝ)) (hρ0 : ∀ i x, 0 ≤ ρ i x) (hρ1 : ∀ x, ∑ i, ρ i x = 1)
    (hρU : ∀ x i, ρ i x ≠ 0 → x ∈ U i)
    (τ : ι → C(Y, ℝ)) (hτ0 : ∀ i y, 0 ≤ τ i y) (hτ1 : ∀ y, ∑ i, τ i y = 1)
    (hτV : ∀ y i, τ i y ≠ 0 → y ∈ V i)
    (hf : ∀ J : Finset ι, J.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ J, U i) (⋂ i ∈ J, V i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  have hm : ∀ i, MapsTo f (U i) (V i) := fun i => by
    simpa using (hf {i} (Finset.singleton_nonempty i)).mapsTo
  let F : C(coverCylinder U, coverCylinder V) :=
    ⟨fun z => ⟨(f z.1.1, z.1.2), fun i hi => hm i (z.2 i hi)⟩,
      ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hF : ∃ e : coverCylinder U ≃ₕ coverCylinder V, e.toFun = F := by
    refine exists_homotopyEquiv_of_iUnion_eq_univ (A := fun i => coverPiece U {i})
      (C := fun i => coverPiece V {i}) (iUnion_coverPiece U) (iUnion_coverPiece V)
      (fun i => isClosed_coverPiece U {i}) (fun i => isClosed_coverPiece V {i})
      (fun J hJ => ?_) (fun J hJ => ?_) fun J hJ => ?_
    · rw [biInter_coverPiece]
      exact hasHomotopyExtensionProperty_coverPiece U hJ
    · rw [biInter_coverPiece]
      exact hasHomotopyExtensionProperty_coverPiece V hJ
    · rw [biInter_coverPiece, biInter_coverPiece]
      exact .of_comp_left (g := coverProj V) (fun _ hz => hz) (isHomotopyEquivOn_coverProj V hJ)
        ((hf J hJ).comp (isHomotopyEquivOn_coverProj U hJ))
  obtain ⟨eF, hF⟩ := hF
  obtain ⟨eV, hV'⟩ := exists_homotopyEquiv_coverProj_of_partition τ hτ0 hτ1 hτV
  exact exists_homotopyEquiv_of_comp_right
    (exists_homotopyEquiv_coverProj_of_partition ρ hρ0 hρ1 hρU)
    ⟨eF.trans eV, ContinuousMap.ext fun z => by
      change eV.toFun (eF.toFun z) = _
      rw [hF, hV']
      rfl⟩

/-- The two-element partition of unity `(1 - φ, φ)`. -/
def pairPartition (φ : C(X, ℝ)) (b : Bool) : C(X, ℝ) :=
  bif b then ⟨fun x => 1 - φ x, by fun_prop⟩ else φ

/-- **The gluing lemma for two sets with a given partition of unity.** Let `X = A ∪ B` and
`Y = C ∪ D`, with functions `φ : X → [0, 1]` and `ψ : Y → [0, 1]` such that `φ < 1` only on `A`,
`φ > 0` only on `B`, and likewise for `ψ`, `C`, `D`. If `f : X → Y` restricts to homotopy
equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_union_of_partition {f : C(X, Y)} {A B : Set X} {C D : Set Y}
    (φ : C(X, ℝ)) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφA : ∀ x, φ x ≠ 1 → x ∈ A)
    (hφB : ∀ x, φ x ≠ 0 → x ∈ B)
    (ψ : C(Y, ℝ)) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1) (hψC : ∀ y, ψ y ≠ 1 → y ∈ C)
    (hψD : ∀ y, ψ y ≠ 0 → y ∈ D)
    (hA : IsHomotopyEquivOn f A C) (hB : IsHomotopyEquivOn f B D)
    (hI : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : ∃ e : X ≃ₕ Y, e.toFun = f := by
  refine exists_homotopyEquiv_of_cover_of_partition (U := fun b : Bool => bif b then A else B)
    (V := fun b : Bool => bif b then C else D) (pairPartition φ) ?_ ?_ ?_ (pairPartition ψ) ?_ ?_
    ?_ fun J hJ => ?_
  · intro b x; cases b
    · exact hφ0 x
    · exact sub_nonneg.2 (hφ1 x)
  · intro x; simp [pairPartition]
  · intro x b hb; cases b
    · exact hφB x hb
    · exact hφA x fun h => hb (by simp [pairPartition, h])
  · intro b y; cases b
    · exact hψ0 y
    · exact sub_nonneg.2 (hψ1 y)
  · intro y; simp [pairPartition]
  · intro y b hb; cases b
    · exact hψD y hb
    · exact hψC y fun h => hb (by simp [pairPartition, h])
  have h : ∀ J : Finset Bool, J.Nonempty → J = {true} ∨ J = {false} ∨ J = {true, false} := by
    decide
  rcases h J hJ with rfl | rfl | rfl
  · simpa using hA
  · simpa using hB
  · rw [Finset.set_biInter_insert, Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.set_biInter_singleton]
    exact hI

end Gluing

/-! ## The pieces of a join -/

section Join

open TopComb.QuotientJoin

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

theorem param_homX_mem (y₀ : Y) (q : I × (nearX : Set (QuotientJoin X Y))) :
    (homX (X := X) y₀ q : QuotientJoin X Y) ∈ (nearX : Set (QuotientJoin X Y)) := by
  obtain ⟨r, z⟩ := q
  induction z using subtypeInd with | h p hp => ?_
  have key : (homX (X := X) y₀ (r, ⟨mk p, hp⟩) : QuotientJoin X Y) =
      mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 1 r) :=
    descendHom_mk (U := nearX) (f := fun q : (X × Y × I) × I =>
      mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 1 q.2))
      (fun p p' r h hp => homX_respects p p' r h hp) p hp r
  rw [key, mk_mem_nearX, Set.Icc.coe_convexComb]
  have h0 : (0 : ℝ) < p.2.2 := hp
  have := r.2.1
  have := r.2.2
  change (0 : ℝ) < (1 - (r : ℝ)) * p.2.2 + r * 1
  nlinarith [mul_nonneg r.2.1 (sub_nonneg.2 p.2.2.2.2)]

theorem param_homY_mem (x₀ : X) (q : I × (nearY : Set (QuotientJoin X Y))) :
    (homY (Y := Y) x₀ q : QuotientJoin X Y) ∈ (nearY : Set (QuotientJoin X Y)) := by
  obtain ⟨r, z⟩ := q
  induction z using subtypeInd with | h p hp => ?_
  have key : (homY (Y := Y) x₀ (r, ⟨mk p, hp⟩) : QuotientJoin X Y) =
      mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 r) :=
    descendHom_mk (U := nearY) (f := fun q : (X × Y × I) × I =>
      mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 0 q.2))
      (fun p p' r h hp => homY_respects p p' r h hp) p hp r
  rw [key, mk_mem_nearY, Set.Icc.coe_convexComb]
  have h1 : (p.2.2 : ℝ) < 1 := hp
  have := r.2.1
  have := r.2.2
  change (1 - (r : ℝ)) * p.2.2 + r * 0 < 1
  nlinarith [mul_nonneg r.2.1 p.2.2.2.1]

/-- The inclusion `x ↦ [x, y₀, 1]` into `{t > 0}`. -/
def inXNear (y₀ : Y) : C(X, (nearX : Set (QuotientJoin X Y))) :=
  ⟨fun x => ⟨mk (x, y₀, 1), show (0 : ℝ) < 1 from one_pos⟩, by fun_prop⟩

/-- The inclusion `y ↦ [x₀, y, 0]` into `{t < 1}`. -/
def inYNear (x₀ : X) : C(Y, (nearY : Set (QuotientJoin X Y))) :=
  ⟨fun y => ⟨mk (x₀, y, 0), show (0 : ℝ) < 1 from one_pos⟩, by fun_prop⟩

/-- The deformation of `{t > 0}` onto `X`, inside `{t > 0}`. -/
def homXNear (y₀ : Y) : (ContinuousMap.id (nearX : Set (QuotientJoin X Y))).Homotopy
    ((inXNear y₀).comp toX) where
  toFun q := ⟨homX y₀ q, param_homX_mem y₀ q⟩
  continuous_toFun := (homX y₀).continuous.subtype_mk _
  map_zero_left z := Subtype.ext ((homX y₀).apply_zero z)
  map_one_left z := Subtype.ext ((homX y₀).apply_one z)

/-- The deformation of `{t < 1}` onto `Y`, inside `{t < 1}`. -/
def homYNear (x₀ : X) : (ContinuousMap.id (nearY : Set (QuotientJoin X Y))).Homotopy
    ((inYNear x₀).comp toY) where
  toFun q := ⟨homY x₀ q, param_homY_mem x₀ q⟩
  continuous_toFun := (homY x₀).continuous.subtype_mk _
  map_zero_left z := Subtype.ext ((homY x₀).apply_zero z)
  map_one_left z := Subtype.ext ((homY x₀).apply_one z)

/-- **`{t > 0} ≃ X`** through `[x, y, t] ↦ x`. -/
def nearXEquiv (y₀ : Y) : (nearX : Set (QuotientJoin X Y)) ≃ₕ X where
  toFun := toX
  invFun := inXNear y₀
  left_inv := by
    exact ContinuousMap.Homotopic.symm ⟨homXNear y₀⟩
  right_inv := by
    have h : toX.comp (inXNear (X := X) y₀) = ContinuousMap.id X := by
      ext x
      exact toX_mk (x, y₀, 1) _
    rw [h]

/-- **`{t < 1} ≃ Y`** through `[x, y, t] ↦ y`. -/
def nearYEquiv (x₀ : X) : (nearY : Set (QuotientJoin X Y)) ≃ₕ Y where
  toFun := toY
  invFun := inYNear x₀
  left_inv := by
    exact ContinuousMap.Homotopic.symm ⟨homYNear x₀⟩
  right_inv := by
    have h : toY.comp (inYNear (Y := Y) x₀) = ContinuousMap.id Y := by
      ext y
      exact toY_mk (x₀, y, 0) _
    rw [h]

/-- **`{0 < t < 1} ≃ X × Y`** through `[x, y, t] ↦ (x, y)`. -/
def nearProdEquiv : (nearY ∩ nearX : Set (QuotientJoin X Y)) ≃ₕ X × Y where
  toFun := toProd
  invFun := mid
  left_inv := ContinuousMap.Homotopic.symm ⟨homProd⟩
  right_inv := by
    have h : (toProd (X := X) (Y := Y)).comp mid = ContinuousMap.id (X × Y) :=
      ContinuousMap.ext fun q => toProd_mid q
    rw [h]

/-! ### Continuity at the ends of the join -/

variable {P : Type*} [TopologicalSpace P]

/-- At a point of parameter `0`, a map into the join is continuous when its second coordinate and
its parameter are; the first coordinate is arbitrary if `X` is compact. -/
theorem continuousAt_mk_of_param_zero [CompactSpace X] {a : P → X} {b : P → Y} {c : P → I}
    {p₀ : P} (hb : ContinuousAt b p₀) (hc : ContinuousAt c p₀) (h0 : c p₀ = 0) :
    ContinuousAt (fun p => (mk (a p, b p, c p) : QuotientJoin X Y)) p₀ := by
  intro W hW
  obtain ⟨O, hOW, hO, hmem⟩ := mem_nhds_iff.1 hW
  have hpre : IsOpen (mk ⁻¹' O : Set (X × Y × I)) := hO.preimage continuous_mk
  have hsub : (univ : Set X) ×ˢ ({(b p₀, c p₀)} : Set (Y × I)) ⊆ mk ⁻¹' O := by
    rintro ⟨x, y, t⟩ ⟨-, hyt⟩
    rw [mem_singleton_iff, Prod.mk.injEq] at hyt
    obtain ⟨rfl, rfl⟩ := hyt
    change mk (x, b p₀, c p₀) ∈ O
    rw [mk_eq_of_eq_zero (x' := a p₀) h0]
    exact hmem
  obtain ⟨u, w, -, hw, hu, hbw, huw⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hpre hsub
  have hev : ∀ᶠ p in 𝓝 p₀, (b p, c p) ∈ w := (hb.prodMk hc) (hw.mem_nhds (hbw rfl))
  exact Filter.mem_map.2 (mem_of_superset hev fun p hp => hOW (huw ⟨hu (mem_univ _), hp⟩))

/-- At a point of parameter `1`, a map into the join is continuous when its first coordinate and
its parameter are and its second coordinate takes values in a compact set. -/
theorem continuousAt_mk_of_param_one {a : P → X} {b : P → Y} {c : P → I} {p₀ : P} {K : Set Y}
    (hK : IsCompact K) (hbK : ∀ p, b p ∈ K) (ha : ContinuousAt a p₀) (hc : ContinuousAt c p₀)
    (h1 : c p₀ = 1) :
    ContinuousAt (fun p => (mk (a p, b p, c p) : QuotientJoin X Y)) p₀ := by
  intro W hW
  obtain ⟨O, hOW, hO, hmem⟩ := mem_nhds_iff.1 hW
  have hpre : IsOpen (mk ⁻¹' O : Set (X × Y × I)) := hO.preimage continuous_mk
  have hsub : ({a p₀} : Set X) ×ˢ (K ×ˢ ({1} : Set I)) ⊆ mk ⁻¹' O := by
    rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
    rw [mem_singleton_iff] at hx ht
    subst hx ht
    change mk (a p₀, y, 1) ∈ O
    rw [mk_one (a p₀) y (b p₀), ← h1]
    exact hmem
  obtain ⟨u, w, hu, hw, hau, hKw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.prod isCompact_singleton) hpre hsub
  obtain ⟨u', w', -, hw', hKu', h1w', huw'⟩ :=
    generalized_tube_lemma hK isCompact_singleton hw hKw
  have hev1 : ∀ᶠ p in 𝓝 p₀, a p ∈ u := ha (hu.mem_nhds (hau rfl))
  have hev2 : ∀ᶠ p in 𝓝 p₀, c p ∈ w' := hc (hw'.mem_nhds (by rw [h1]; exact h1w' rfl))
  exact Filter.mem_map.2 (mem_of_superset (hev1.and hev2) fun p hp =>
    hOW (huw ⟨hp.1, huw' ⟨hKu' (hbK p), hp.2⟩⟩))

end Join

end SphericalRips.JoinDec
