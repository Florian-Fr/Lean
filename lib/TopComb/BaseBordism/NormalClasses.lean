module

public import TopComb.FramedManifolds.PointSets
public import TopComb.Index.OrientationCalculus
public import TopComb.TransformationGroups.KnotSpaceExamples.NormalOrientation

@[expose] public section

/-!
# Orientations of submanifolds with a normal class

Let `B` be an oriented manifold, `A` a subset of `B` and `U ∈ Hʳ(B, B ∖ A; ℝ)`. A *Thom chart* of
`A` is an open embedding `e : G × F → B`, `dim F = r`, with `e⁻¹(A) = G × 0` such that `U` restricts
to a positive multiple of a fixed generator `u` of `Hʳ(F, F ∖ 0; ℝ)` on the fibre `0 × F`. If `A` is
covered by Thom charts whose transition maps are homotopic to linear maps in the direction of `F`,
near each point of `A` and through maps without other zeros, then `A` is orientable
(`TopComb.BaseBordism.nonempty_orientation_of_isThomChart`): the class `U` forces the determinants
of the linear maps to be positive.
-/

noncomputable section

open Set Function Topology TauCeti CategoryTheory Module unitInterval ContinuousMap
open TopComb.FramedManifolds TopComb.EquivHopf

attribute [local instance] TopComb.EquivHopf.prodModel

namespace TopComb.BaseBordism

variable {B G F : Type} [TopologicalSpace B] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

/-- **Thom charts** of a subset `A` with respect to a class `U` of `(B, B ∖ A)`: open embeddings
`e : G × F → B` with `e⁻¹(A) = G × 0`, together with a function `w` with `w(e(x, y)) = c(y) y`,
`c > 0`, such that `U` restricts to a positive multiple of `u` on the fibre `0 × F`. -/
structure IsThomChart (A : Set B) (U : PairH ℝ B Aᶜ r) (u : PairH ℝ F {0}ᶜ r) (e : C(G × F, B))
    (w : B → F) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  mem_iff (p : G × F) : e p ∈ A ↔ p.2 = 0
  exists_eq : ∃ c : F → ℝ, Continuous c ∧ (∀ z, 0 < c z) ∧ ∀ p, w (e p) = c p.2 • p.2
  exists_pos : ∃ (hf : MapsTo (e.comp ⟨fun y : F => (0, y), by fun_prop⟩) {0}ᶜ Aᶜ) (c : ℝ),
    0 < c ∧ pairPull (e.comp ⟨fun y : F => (0, y), by fun_prop⟩) hf r U = c • u

/-- **Linear transitions** at a point `b`: near `b` the functions `L ∘ w` and `w'`, for a linear
automorphism `L`, are homotopic through functions with zeros only on `A`. -/
def IsLinearTransition (A : Set B) (w w' : B → F) (b : B) : Prop :=
  ∃ (L : F ≃L[ℝ] F) (V : Set B) (M : C(I × V, F)), IsOpen V ∧ b ∈ V ∧
    (∀ z, M (0, z) = L (w z)) ∧ (∀ z, M (1, z) = w' z) ∧ ∀ t z, M (t, z) = 0 → z.1 ∈ A

namespace IsThomChart

variable {A : Set B} {U : PairH ℝ B Aᶜ r} {u : PairH ℝ F {0}ᶜ r} {e e' : C(G × F, B)} {w w' : B → F}

/-- The chart `x ↦ e(x, 0)` of `A` given by a Thom chart `e`. -/
def zeroChart (he : IsThomChart A U u e w) : C(G, A) where
  toFun x := ⟨e (x, 0), (he.mem_iff _).2 rfl⟩
  continuous_toFun := by fun_prop

omit [NormedSpace ℝ G] in
theorem isOpenEmbedding_zeroChart (he : IsThomChart A U u e w) : IsOpenEmbedding he.zeroChart := by
  refine ⟨.of_comp he.zeroChart.continuous continuous_subtype_val
    (he.isOpenEmbedding.isEmbedding.comp (IsEmbedding.of_comp (g := Prod.fst) (by fun_prop)
      (by fun_prop) IsEmbedding.id : IsEmbedding fun x : G => (x, (0 : F)))), ?_⟩
  have : range he.zeroChart = Subtype.val ⁻¹' range e := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl⟩
    · rintro ⟨p, hp⟩
      have h₁ : p.2 = 0 := (he.mem_iff p).1 (hp ▸ a.2)
      exact ⟨p.1, Subtype.ext ((congrArg e (Prod.ext rfl h₁.symm : (p.1, (0 : F)) = p)).trans hp)⟩
  rw [this]
  exact he.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

/-- Restriction of the class `U` along a map `f = e ∘ (x, y)` of a pair `(D, D')` into a Thom chart
with a contractible first coordinate: the positive multiple of `y^*u`. -/
theorem pairPull_eq (he : IsThomChart A U u e w) : ∃ c : ℝ, 0 < c ∧
    ∀ {D : Type} [TopologicalSpace D] {D' : Set D} (x : C(D, G)) (y : C(D, F))
      (hy : MapsTo y D' {0}ᶜ) (hf : MapsTo (e.comp (x.prodMk y)) D' Aᶜ),
      pairPull (e.comp (x.prodMk y)) hf r U = c • pairPull y hy r u := by
  obtain ⟨h₀, c, hc, hU⟩ := he.exists_pos
  refine ⟨c, hc, fun {D _ D'} x y hy hf => ?_⟩
  let H : ((e.comp ⟨fun y : F => (0, y), by fun_prop⟩).comp y).Homotopy (e.comp (x.prodMk y)) :=
    { toFun := fun q => e ((q.1 : ℝ) • x q.2, y q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => congrArg e (Prod.ext (zero_smul ℝ _) rfl)
      map_one_left := fun z => congrArg e (Prod.ext (one_smul ℝ _) rfl) }
  let i : C(F, B) := e.comp ⟨fun y : F => (0, y), by fun_prop⟩
  have h₂ : MapsTo (i.comp y) D' Aᶜ := fun z hz => h₀ (hy hz)
  have h₁ : pairPull (i.comp y) h₂ r U = pairPull (e.comp (x.prodMk y)) hf r U :=
    LinearMap.congr_fun (pairPull_eq_of_homotopy h₂ hf H
      (fun t z hz hzA => hy hz ((he.mem_iff _).1 hzA)) r) U
  have h₃ : pairPull y hy r (pairPull i h₀ r U) = pairPull (i.comp y) h₂ r U :=
    pairPull_pairPull y hy i h₀ r U
  have h₄ : pairPull i h₀ r U = c • u := hU
  rw [← h₁, ← h₃, h₄, map_smul]

/-- The property of the functions on `G × F` whose zeros lie in `G × 0`. -/
def NoZero {S D : Type} [TopologicalSpace S] [TopologicalSpace D] (d₀ : D) (f : C(S × D, F)) :
    Prop := ∀ p, f p = 0 → p.2 = d₀

/-- Scaling by a positive function is homotopic to the identity without further zeros. -/
theorem homotopicWith_smul {S D : Type} [TopologicalSpace S] [TopologicalSpace D] {d₀ : D}
    {f : C(S × D, F)} (hf : NoZero d₀ f) (c : C(S × D, ℝ)) (hc : ∀ p, 0 < c p) :
    HomotopicWith f (c • f) (NoZero d₀) :=
  ⟨{ toFun := fun q => ((1 - (q.1 : ℝ)) + q.1 * c q.2) • f q.2
     continuous_toFun := by fun_prop
     map_zero_left := fun p => by simp
     map_one_left := fun p => by simp
     prop' := fun t p hp => hf p (by
      refine (smul_eq_zero.1 hp).resolve_left (ne_of_gt ?_)
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [h]
        have := hc p
        linarith
      · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg t.2.1 (hc p).le)) }⟩

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ F] [T2Space B] [ChartedSpace (G × F) B]
  [ChartedSpace G A] {n : ℕ}

omit [ChartedSpace G A] in
/-- **Comparison of two Thom charts** at a common point with a linear transition: if the orientation
of `B` is in the Thom chart `e` the product of the orientation `s` of `G` and an orientation `t` of
`F`, and in the Thom chart `e'` the product of `s'` and `t`, then `s` and `s'` give the same local
orientation of `A` at this point. -/
theorem localOrientationEquiv_eq (he : IsThomChart A U u e w) (he' : IsThomChart A U u e' w')
    (hu : u ≠ 0)
    (o : HomologicalOrientation B (G × F) n) (t : HomologicalOrientation F F (finrank ℝ F))
    (h : finrank ℝ G + finrank ℝ F = n) {s s' : HomologicalOrientation G G (finrank ℝ G)}
    (hs : ∀ x y, CupOriented h (s x) (t y) (o.comap he.isOpenEmbedding (x, y)))
    (hs' : ∀ x y, CupOriented h (s' x) (t y) (o.comap he'.isOpenEmbedding (x, y)))
    (z : ∀ a : A, LocalOrientation A a (finrank ℝ G)) {v v' : G}
    (hv : he.zeroChart v = he'.zeroChart v') (hT : IsLinearTransition A w w' (e (v, 0)))
    (hz : he.isOpenEmbedding_zeroChart.localOrientationEquiv v _ (s v) = z (he.zeroChart v)) :
    he'.isOpenEmbedding_zeroChart.localOrientationEquiv v' _ (s' v') = z (he'.zeroChart v') := by
  have hv₀ : e (v, 0) = e' (v', 0) := congrArg Subtype.val hv
  obtain ⟨L, V, M, hV, hvV, hM₀, hM₁, hM⟩ := hT
  -- a product of balls on which the transition map is defined
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1
    (((he'.isOpenEmbedding.isOpen_range.inter hV).preimage e.continuous).mem_nhds
      (show e (v, 0) ∈ range e' ∩ V from ⟨hv₀ ▸ mem_range_self _, hvV⟩))
  let S : TopologicalSpace.Opens G := ⟨Metric.ball v ρ, Metric.isOpen_ball⟩
  let D : TopologicalSpace.Opens F := ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩
  let iS : C(S, G) := ⟨Subtype.val, continuous_subtype_val⟩
  let iD : C(D, F) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiS : IsOpenEmbedding iS := S.isOpenEmbedding'
  have hiD : IsOpenEmbedding iD := D.isOpenEmbedding'
  let v₀ : S := ⟨v, Metric.mem_ball_self hρ⟩
  let d₀ : D := ⟨0, Metric.mem_ball_self hρ⟩
  have hi (p : S × D) : e (iS p.1, iD p.2) ∈ range e' ∩ V := hρV (by
    rw [← ball_prod_same]
    exact ⟨p.1.2, p.2.2⟩)
  -- the transition map
  let g : C(S × D, G × F) :=
    ⟨fun p => he'.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨e (iS p.1, iD p.2), (hi p).1⟩, by
      fun_prop⟩
  have hg (p : S × D) : e' (g p) = e (iS p.1, iD p.2) :=
    congrArg Subtype.val (he'.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨e (iS p.1, iD p.2), (hi p).1⟩)
  have hgi : e' ∘ g = e ∘ (iS.prodMap iD) := funext hg
  have hgo : IsOpenEmbedding g := .of_comp _ he'.isOpenEmbedding
    (hgi ▸ he.isOpenEmbedding.comp (hiS.prodMap hiD))
  have hg₂ (p : S × D) : (g p).2 = 0 ↔ p.2 = d₀ := by
    rw [← he'.mem_iff, hg, he.mem_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  -- its restriction to the first factor
  let γ : C(S, G) := ⟨fun x => (g (x, d₀)).1, by fun_prop⟩
  have hgγ (x : S) : g (x, d₀) = (γ x, 0) := Prod.ext rfl ((hg₂ _).2 rfl)
  have hγz : he'.zeroChart ∘ γ = he.zeroChart ∘ iS := funext fun x => Subtype.ext (by
    change e' (γ x, 0) = e (x, 0)
    rw [← hgγ, hg]
    rfl)
  have hγo : IsOpenEmbedding γ := .of_comp _ he'.isOpenEmbedding_zeroChart
    (hγz ▸ he.isOpenEmbedding_zeroChart.comp hiS)
  have hγv : γ v₀ = v' :=
    he'.isOpenEmbedding_zeroChart.injective ((congrFun hγz v₀).trans hv)
  have hgv : g (v₀, d₀) = (v', 0) := by rw [hgγ, hγv]
  -- the second component is homotopic to the linear map
  let L₀ : C(F, F) := ⟨L, L.continuous⟩
  let δ : C(D, F) := L₀.comp iD
  let g₂ : C(S × D, F) := ⟨fun p => (g p).2, by fun_prop⟩
  let pD : C(S × D, D) := ContinuousMap.snd
  obtain ⟨N⟩ : HomotopicWith (δ.comp pD) g₂ (NoZero d₀) := by
    obtain ⟨c, hc, hc₀, hce⟩ := he.exists_eq
    obtain ⟨c', hc', hc₀', hce'⟩ := he'.exists_eq
    have h₁ := homotopicWith_smul (f := δ.comp pD) (d₀ := d₀)
      (fun p hp => Subtype.ext (L.injective (hp.trans (map_zero L).symm)))
      ((⟨c, hc⟩ : C(F, ℝ)).comp (iD.comp pD)) (fun p => hc₀ _)
    have h₂ := homotopicWith_smul (f := g₂) (d₀ := d₀) (fun p hp => (hg₂ p).1 hp)
      ((⟨c', hc'⟩ : C(F, ℝ)).comp g₂) (fun p => hc₀' _)
    refine h₁.trans (HomotopicWith.trans ⟨?_⟩ h₂.symm)
    exact {
      toFun := fun q => M (q.1, ⟨e (iS q.2.1, iD q.2.2), (hi q.2).2⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => (hM₀ _).trans (by
        change L (w (e (iS p.1, iD p.2))) = c (iD p.2) • L (iD p.2)
        rw [hce, map_smul])
      map_one_left := fun p => (hM₁ _).trans (by
        change w' (e (iS p.1, iD p.2)) = c' (g p).2 • (g p).2
        rw [← hg, hce'])
      prop' := fun τ p hp => Subtype.ext ((he.mem_iff _).1 (hM _ _ hp)) }
  have hN (τ : I) (p : S × D) (hp : N (τ, p) = 0) : p.2 = d₀ := N.prop τ p hp
  -- the determinant is positive
  have hL : 0 < (L : F →L[ℝ] F).det := by
    obtain ⟨c, hc, hce⟩ := he.pairPull_eq
    obtain ⟨c', hc', hce'⟩ := he'.pairPull_eq
    have hD (y : D) (hy : y ≠ d₀) : iD y ≠ 0 := fun h => hy (Subtype.ext h)
    let sec : C(D, S × D) := (ContinuousMap.const D v₀).prodMk (ContinuousMap.id D)
    have h₀ : e.comp ((ContinuousMap.const D v).prodMk iD) =
        e'.comp ((ContinuousMap.fst.comp (g.comp sec)).prodMk (g₂.comp sec)) :=
      ContinuousMap.ext fun y => (hg (v₀, y)).symm
    have hm₁ : MapsTo iD ({d₀}ᶜ : Set D) {0}ᶜ := hD
    have hm₂ : MapsTo (e.comp ((ContinuousMap.const D v).prodMk iD)) ({d₀}ᶜ : Set D) Aᶜ :=
      fun y hy hyA => hD y hy ((he.mem_iff _).1 hyA)
    have hm₃ : MapsTo (g₂.comp sec) ({d₀}ᶜ : Set D) {0}ᶜ := fun y hy hy' => hy ((hg₂ _).1 hy')
    have hL₀ : MapsTo L₀ {0}ᶜ {0}ᶜ := fun y hy hy' =>
      hy (L.injective (hy'.trans (map_zero L).symm))
    have hm₄ : MapsTo δ ({d₀}ᶜ : Set D) {0}ᶜ := hL₀.comp hm₁
    let N' : δ.Homotopy (g₂.comp sec) :=
      { toFun := fun q => N (q.1, sec q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun y => N.map_zero_left _
        map_one_left := fun y => N.map_one_left _ }
    have h₁ := hce _ iD hm₁ hm₂
    have h₂ := hce' _ (g₂.comp sec) hm₃ (h₀ ▸ hm₂)
    have h₃ := (LinearMap.congr_fun (pairPull_congr h₀ hm₂ (h₀ ▸ hm₂) r) U)
    have h₄ := LinearMap.congr_fun (pairPull_eq_of_homotopy (k := ℝ) hm₄ hm₃ N'
      (fun τ y hy hy' => hy (hN τ _ hy')) r) u
    have h₅ : pairPull δ hm₄ r u = ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) •
        pairPull iD hm₁ r u := by
      rw [← map_zsmul, ← pairPull_linear L hL₀]
      exact (pairPull_pairPull _ _ _ _ r u).symm
    have h₆ : pairPull iD hm₁ r u ≠ 0 := fun h₆ => hu
      ((bijective_pairPull_of_isOpenEmbedding (k := ℝ) hiD isClosed_singleton
        (fun y hy => ⟨d₀, (mem_singleton_iff.1 hy).symm⟩) hm₁
        (fun y hy hy' => hy (congrArg iD hy')) r).1 (h₆.trans (map_zero _).symm))
    rw [h₁, h₂, ← h₄, h₅, ← Int.cast_smul_eq_zsmul ℝ, smul_smul] at h₃
    have h₇ := smul_left_injective ℝ h₆ h₃
    by_contra hcon
    have h₈ : ((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) ≤ 0 := by
      rcases (not_lt.1 hcon).eq_or_lt with h₉ | h₉
      · rw [h₉, sign_zero]
        exact le_rfl
      · rw [sign_neg h₉]
        decide
    have h₉ : (((SignType.sign (L : F →L[ℝ] F).det : SignType) : ℤ) : ℝ) ≤ 0 :=
      Int.cast_nonpos.2 h₈
    have h₁₀ : c = c' * _ := h₇
    nlinarith
  -- the transition map is homotopic to `γ × L`
  have hγi {x : S} (h : γ x = v') : x = v₀ := hγo.injective (h.trans hγv.symm)
  let T : C(I × D, D) := ⟨fun p => ⟨(p.1 : ℝ) • (p.2 : F), by
      have h₁ : ‖(p.2 : F)‖ < ρ := mem_ball_zero_iff.1 p.2.2
      refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ h₁)
      rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) p.1.2.2⟩, by fun_prop⟩
  let m₁ : C(S × D, G × F) := ⟨fun p => ((g p).1, δ p.2), by fun_prop⟩
  let K₁ : m₁.Homotopy g := {
    toFun := fun q => ((g q.2).1, N q)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Prod.ext rfl (N.map_zero_left p)
    map_one_left := fun p => Prod.ext rfl (N.map_one_left p) }
  let K₂ : (γ.prodMap δ).Homotopy m₁ := {
    toFun := fun q => ((g (q.2.1, T (q.1, q.2.2))).1, δ q.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Prod.ext (congrArg (fun d => (g (p.1, d)).1)
      (Subtype.ext (zero_smul ℝ (p.2 : F)))) rfl
    map_one_left := fun p => Prod.ext (congrArg (fun d => (g (p.1, d)).1)
      (Subtype.ext (one_smul ℝ (p.2 : F)))) rfl }
  have hδ {y : D} (h : δ y = 0) : y = d₀ :=
    Subtype.ext (L.injective (h.trans (map_zero L).symm))
  have hK₁ (τ : I) (p : S × D) (hp : K₁ (τ, p) = (v', 0)) : p = (v₀, d₀) := by
    have h₁ : p.2 = d₀ := hN τ p (congrArg Prod.snd hp)
    exact hgo.injective ((Prod.ext (congrArg Prod.fst hp : (g p).1 = v') ((hg₂ p).2 h₁) :
      g p = (v', 0)).trans hgv.symm)
  have hK₂ (τ : I) (p : S × D) (hp : K₂ (τ, p) = (v', 0)) : p = (v₀, d₀) := by
    have h₁ : p.2 = d₀ := hδ (congrArg Prod.snd hp)
    refine Prod.ext (hγi ?_) h₁
    have h₂ : (g (p.1, T (τ, p.2))).1 = v' := congrArg Prod.fst hp
    rwa [h₁, show T (τ, d₀) = d₀ from Subtype.ext (smul_zero _)] at h₂
  have hm₁ : m₁ ⁻¹' {(v', 0)} ⊆ {(v₀, d₀)} := fun p hp => hK₂ 1 p ((K₂.map_one_left p).trans hp)
  have hm₂ : (γ.prodMap δ) ⁻¹' {(v', 0)} ⊆ {(v₀, d₀)} :=
    fun p hp => hK₂ 0 p ((K₂.map_zero_left p).trans hp)
  have hm₀ : g ⁻¹' {(v', 0)} ⊆ {(v₀, d₀)} := fun p hp => hK₁ 1 p ((K₁.map_one_left p).trans hp)
  have H : localHomologyMap intCoeff g hm₀ n = localHomologyMap intCoeff (γ.prodMap δ) hm₂ n :=
    (localHomologyMap_eq_of_homotopy _ K₁ (fun τ p hp h => hp (hK₁ τ p h)) hm₁ hm₀ n).symm.trans
      (localHomologyMap_eq_of_homotopy _ K₂ (fun τ p hp h => hp (hK₂ τ p h)) hm₂ hm₁ n).symm
  -- the orientation of `G × F` pulled back in the two ways
  have hδo : IsOpenEmbedding δ := L.toHomeomorph.isOpenEmbedding.comp hiD
  have h₁ : (o.comap he.isOpenEmbedding).comap (hiS.prodMap hiD) (v₀, d₀) =
      (o.comap he'.isOpenEmbedding).comap (hγo.prodMap hδo) (v₀, d₀) := by
    refine Eq.trans ?_ (comap_apply_eq_of_localHomologyMap (j := g)
      (j' := γ.prodMap δ) hgo (hγo.prodMap hδo) (o.comap he'.isOpenEmbedding) hgv
      (Prod.ext hγv (map_zero L)) hm₀ hm₂ H)
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
    exact congrArg (fun q => q (v₀, d₀)) (o.comap_congr _ _ hgi.symm)
  have h₂ := CupOriented.comap hiS hiD s t (o.comap he.isOpenEmbedding) v₀ d₀ (hs _ _)
  have h₃ := CupOriented.comap hγo hδo s' t (o.comap he'.isOpenEmbedding) v₀ d₀ (hs' _ _)
  have ht : t.comap hδo = t.comap hiD := by
    have h₄ := OrientationCalculus.comap_continuousLinearEquiv_of_det_pos t rfl L hL
    conv_rhs => rw [← h₄, HomologicalOrientation.comap_comap]
    rfl
  rw [ht] at h₃
  have h₄ : s.comap hiS v₀ = s'.comap hγo v₀ := h₂.left_unique (h₁ ▸ h₃)
  -- the two orientations of `A`
  have h₅ := localOrientationEquiv_eq_of_eq (he.isOpenEmbedding_zeroChart.comp hiS)
    (he'.isOpenEmbedding_zeroChart.comp hγo) hγz.symm z
    ((localOrientationEquiv_comp_comap he.isOpenEmbedding_zeroChart hiS s v₀).trans hz)
  rw [h₄, localOrientationEquiv_comp_comap he'.isOpenEmbedding_zeroChart hγo s' v₀] at h₅
  change he'.isOpenEmbedding_zeroChart.localOrientationEquiv (γ v₀) _ (s' (γ v₀)) =
    z (he'.zeroChart (γ v₀)) at h₅
  generalize γ v₀ = x at h₅ hγv
  subst hγv
  exact h₅

end IsThomChart

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ F] [T2Space B] [ChartedSpace (G × F) B]
  {A : Set B} [ChartedSpace G A] {n : ℕ}

/-- **Orientations of submanifolds with a normal class**: let `A` be a submanifold of an oriented
manifold `B` and `U` a class of `(B, B ∖ A)`. If there is a Thom chart at each point of `A`, and if
the transitions between these charts are linear in the sense of
`TopComb.BaseBordism.IsLinearTransition`, then `A` is orientable. -/
theorem nonempty_orientation_of_isThomChart (hf : 0 < finrank ℝ F)
    (h : finrank ℝ G + finrank ℝ F = n) (o : HomologicalOrientation B (G × F) n)
    {U : PairH ℝ B Aᶜ r} {u : PairH ℝ F {0}ᶜ r} (hu : u ≠ 0) (e : A → C(G × F, B)) (w : A → B → F)
    (he : ∀ a, IsThomChart A U u (e a) (w a)) (he₀ : ∀ a, e a (0, 0) = a)
    (hT : ∀ a a' : A, ∀ b ∈ range (e a), b ∈ range (e a') → b ∈ A →
      IsLinearTransition A (w a) (w a') b) :
    Nonempty (HomologicalOrientation A G (finrank ℝ G)) := by
  obtain hG | hG := (finrank ℝ G).eq_zero_or_pos
  · exact nonempty_orientation_of_finrank_eq_zero hG
  obtain ⟨t⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := F) (E := F) rfl
  choose s hs using fun a => exists_left_orientation hG hf t h (o.comap (he a).isOpenEmbedding)
  have h₀ (a : A) : (he a).zeroChart 0 = a := Subtype.ext (he₀ a)
  choose z hz using fun a => exists_localOrientation_of_embedding
    (he a).isOpenEmbedding_zeroChart (s a) (h₀ a)
  obtain ⟨v, -⟩ := exists_orientation_of_local (E := G) z fun a =>
    ⟨(he a).zeroChart, (he a).isOpenEmbedding_zeroChart, s a, ⟨0, h₀ a⟩, fun y =>
      (he ((he a).zeroChart y)).localOrientationEquiv_eq (he a) hu o t h (hs _) (hs a) z
        (h₀ _) (hT _ _ _ (mem_range_self _) (by
          rw [he₀]
          exact ⟨(y, 0), rfl⟩) (by
          rw [he₀]
          exact ((he a).zeroChart y).2)) (hz _ z rfl)⟩
  exact ⟨v⟩

end TopComb.BaseBordism
