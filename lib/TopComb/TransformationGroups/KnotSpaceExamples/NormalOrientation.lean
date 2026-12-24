module

public import TopComb.Index.EquivHopf.OrderedProduct
public import TopComb.Index.EquivHopf.OrientationGlue

/-!
# Orientations of submanifolds with a framed normal direction

Let `B` be an oriented manifold, `F` a vector space and `w : B → F` a map with zero set `A`. An
open embedding `e : E × F → B` with `e⁻¹(A) = E × 0` is a *normal chart* of `w` when `w ∘ e` is
homotopic to the projection `E × F → F` through maps vanishing exactly on `E × 0`. If `A` is
covered by normal charts, then the orientation of `B` and an orientation of `F` give an
orientation of the manifold `A` (`TopComb.nonempty_orientation_of_isNormalChart`).

For two normal charts `e`, `e'` and a point `a ∈ A` in both images, the transition map
`g = e'⁻¹ ∘ e` is homotopic near the point of `a` to the product of its restriction `γ` to `E` and
the identity of `F`, through maps taking the value at this point only once. Therefore `g` and
`γ × 1` agree on the local homology groups, and the two orientations of `E` obtained by dividing
the orientations of `E × F` by the one of `F` correspond to each other under `γ`.
-/

@[expose] public section

noncomputable section

open Set Function Topology TauCeti CategoryTheory Module unitInterval

namespace TopComb

open EquivHopf TopPair TopCat

attribute [local instance] EquivHopf.prodModel

/-! ### Cancellation in ordered products of local orientations -/

section Cancel

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} {h : finrank ℝ E + finrank ℝ F = n}

/-- Two local orientations at a point of a manifold agree or are opposite. -/
theorem localOrientation_eq_or_eq_neg {x : M} (s s' : LocalOrientation M x (finrank ℝ E)) :
    s' = s ∨ s' = -s := by
  rcases IsLocalOrientation.eq_or_eq_neg
      (singularHomologyComplSingletonFinrankIso _ (chartAt E x) (mem_chart_source E x))
      s.property s'.property with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (Subtype.ext h)

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [FiniteDimensional ℝ F] [ChartedSpace F N] in
/-- Reversing the first factor reverses the ordered product. -/
theorem _root_.TopComb.EquivHopf.CupOriented.neg_left {x : M} {y : N}
    {s : LocalOrientation M x (finrank ℝ E)} {t : LocalOrientation N y (finrank ℝ F)}
    {u : LocalOrientation (M × N) (x, y) n} (hu : CupOriented h s t u) :
    CupOriented h (-s) t (-u) := by
  intro a b ha hb
  have h₁ : (pointPair x).singularKronecker ℤ _ (-a) s.val = 1 := by
    rw [← ha, LocalOrientation.coe_neg, map_neg, map_neg]
    rfl
  have h₂ := hu (-a) b h₁ hb
  have h₃ : pointCup h (-a) b = -pointCup h a b := by
    simp only [pointCup, map_neg, LinearMap.neg_apply]
    rfl
  rw [h₃, map_neg] at h₂
  rw [LocalOrientation.coe_neg, map_neg]
  exact h₂

/-- **Cancellation of the second factor** of an ordered product of local orientations. -/
theorem _root_.TopComb.EquivHopf.CupOriented.left_unique {x : M} {y : N}
    {s s' : LocalOrientation M x (finrank ℝ E)} {t : LocalOrientation N y (finrank ℝ F)}
    {u : LocalOrientation (M × N) (x, y) n}
    (hu : CupOriented h s t u) (hv : CupOriented h s' t u) : s = s' := by
  rcases localOrientation_eq_or_eq_neg s s' with h₁ | h₁
  · exact h₁.symm
  · subst h₁
    have h₂ := hu.neg_left.unique hv
    let a := s.cohomologyClass (chartAt E x) (mem_chart_source E x)
    let b := t.cohomologyClass (chartAt F y) (mem_chart_source F y)
    have h₃ := hu a b (s.kronecker_cohomologyClass _ _) (t.kronecker_cohomologyClass _ _)
    rw [← h₂, LocalOrientation.coe_neg, map_neg] at h₃
    have h₄ := hu a b (s.kronecker_cohomologyClass _ _) (t.kronecker_cohomologyClass _ _)
    exact absurd ((congrArg Neg.neg h₄).symm.trans h₃) (by decide)

/-- **Division of orientations**: an orientation of `E × F` is the ordered product of an
orientation of `E` and a given orientation of `F`. -/
theorem exists_left_orientation (he : 0 < finrank ℝ E) (hf : 0 < finrank ℝ F)
    (t : HomologicalOrientation F F (finrank ℝ F)) (h : finrank ℝ E + finrank ℝ F = n)
    (w : HomologicalOrientation (E × F) (E × F) n) :
    ∃ s : HomologicalOrientation E E (finrank ℝ E),
      ∀ x y, CupOriented h (s x) (t y) (w (x, y)) := by
  obtain ⟨s⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) (E := E) rfl
  obtain ⟨v, hv⟩ := exists_cupOriented_linear he hf s t h
  rcases HomologicalOrientation.eq_or_eq_neg (finrank_prod.trans h) v w with rfl | rfl
  · exact ⟨s, hv⟩
  · exact ⟨-s, fun x y => (hv x y).neg_left⟩

end Cancel

/-! ### Pulling back along two embeddings with the same local homology map -/

section Comap

variable {P N E : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E P]
  [ChartedSpace E N] {d : ℕ}

/-- The local homology map of an open embedding carries a pulled back orientation to the original
one. -/
theorem localHomologyMap_comap_val {j : C(P, N)} (hj : IsOpenEmbedding j)
    (o : HomologicalOrientation N E d) {x : P} {y : N} (hx : j x = y) (h : j ⁻¹' {y} ⊆ {x}) :
    localHomologyMap intCoeff j h d (o.comap hj x).val = (o y).val := by
  subst hx
  rw [← HomologicalOrientation.localOrientationEquiv_comap_apply o hj x,
    IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_congr _ (ContinuousMap.ext fun _ => rfl : ⟨j, hj.continuous⟩ = j)]

/-- Two open embeddings with the same local homology map at a point pull an orientation back to
the same local orientation at this point. -/
theorem comap_apply_eq_of_localHomologyMap {j j' : C(P, N)} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') (o : HomologicalOrientation N E d) {x : P} {y : N} (hx : j x = y)
    (hx' : j' x = y) (h : j ⁻¹' {y} ⊆ {x}) (h' : j' ⁻¹' {y} ⊆ {x})
    (H : localHomologyMap intCoeff j h d = localHomologyMap intCoeff j' h' d) :
    o.comap hj x = o.comap hj' x := by
  have h₁ := (localHomologyMap_comap_val hj o hx h).trans
    ((localHomologyMap_comap_val hj' o hx' h').symm.trans
      (congrArg (fun q => q (o.comap hj' x).val) H).symm)
  subst hx
  apply (hj.localOrientationEquiv x d).injective
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, IsOpenEmbedding.coe_localOrientationEquiv,
    localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_congr _ (ContinuousMap.ext fun _ => rfl : ⟨j, hj.continuous⟩ = j)]
  exact h₁

/-- The local orientation given by an orientation in a chart can be computed in a smaller chart. -/
theorem localOrientationEquiv_comp_comap {Q : Type} [TopologicalSpace Q] [T2Space Q]
    {f : N → Q} (hf : IsOpenEmbedding f) {j : C(P, N)} (hj : IsOpenEmbedding j)
    (o : HomologicalOrientation N E d) (x : P) :
    (hf.comp hj).localOrientationEquiv x d (o.comap hj x) =
      hf.localOrientationEquiv (j x) d (o (j x)) := by
  rw [← IsOpenEmbedding.localOrientationEquiv_trans hj hf, Equiv.trans_apply,
    HomologicalOrientation.localOrientationEquiv_comap_apply]

omit [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E P] [ChartedSpace E N] in
theorem localOrientationEquiv_eq_of_eq {f f' : P → N} (hf : IsOpenEmbedding f)
    (hf' : IsOpenEmbedding f') (h : f = f') (z : ∀ a : N, LocalOrientation N a d) {x : P}
    {s : LocalOrientation P x d} (hz : hf.localOrientationEquiv x d s = z (f x)) :
    hf'.localOrientationEquiv x d s = z (f' x) := by
  subst h
  exact hz

end Comap

/-! ### Manifolds of dimension zero -/

/-- A point has local data for the gluing of orientations. -/
theorem exists_localOrientation_of_embedding {A E : Type} [TopologicalSpace A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {f : E → A}
    (hf : IsOpenEmbedding f) (s : HomologicalOrientation E E d) {a : A} (ha : f 0 = a) :
    ∃ z : LocalOrientation A a d, ∀ z' : ∀ a, LocalOrientation A a d, z' a = z →
      hf.localOrientationEquiv 0 d (s 0) = z' (f 0) := by
  subst ha
  exact ⟨_, fun z' h => h.symm⟩

/-- **Manifolds of dimension zero are orientable.** -/
theorem nonempty_orientation_of_finrank_eq_zero {A E : Type} [TopologicalSpace A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E A]
    (hE : finrank ℝ E = 0) : Nonempty (HomologicalOrientation A E (finrank ℝ E)) := by
  have : Subsingleton E := finrank_zero_iff.1 hE
  obtain ⟨s⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) (E := E) rfl
  choose f hf ha using exists_full_chart (M := A) E
  have h₀ (a : A) : f a 0 = a := by
    obtain ⟨x, hx⟩ := ha a
    rwa [Subsingleton.elim 0 x]
  choose z hz using fun a => exists_localOrientation_of_embedding (hf a) s (h₀ a)
  obtain ⟨v, -⟩ := exists_orientation_of_local (E := E) z fun a =>
    ⟨f a, hf a, s, ha a, fun y => by
      rw [Subsingleton.elim y 0]
      exact hz a z rfl⟩
  exact ⟨v⟩

/-! ### Normal charts -/

section NormalChart

variable {B E F : Type} [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Normal charts**: an open embedding `e : E × F → B` with `e⁻¹(A) = E × 0` is a normal chart
of the map `w : B → F` when `w ∘ e` is homotopic to the projection `E × F → F` through maps
vanishing exactly on `E × 0`. -/
structure IsNormalChart (w : C(B, F)) (A : Set B) (e : C(E × F, B)) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  mem_iff (p : E × F) : e p ∈ A ↔ p.2 = 0
  exists_homotopy : ∃ G : C(I × (E × F), F), (∀ p, G (0, p) = w (e p)) ∧ (∀ p, G (1, p) = p.2) ∧
    ∀ t p, G (t, p) = 0 → p.2 = 0

namespace IsNormalChart

variable {w : C(B, F)} {A : Set B} {e e' : C(E × F, B)}

/-- The chart `x ↦ e(x, 0)` of `A` given by a normal chart `e`. -/
def zeroChart (he : IsNormalChart w A e) : C(E, A) where
  toFun x := ⟨e (x, 0), (he.mem_iff _).2 rfl⟩
  continuous_toFun := by fun_prop

omit [T2Space B] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
theorem isOpenEmbedding_zeroChart (he : IsNormalChart w A e) : IsOpenEmbedding he.zeroChart := by
  refine ⟨.of_comp he.zeroChart.continuous continuous_subtype_val
    (he.isOpenEmbedding.isEmbedding.comp (IsEmbedding.of_comp (g := Prod.fst) (by fun_prop)
      (by fun_prop) IsEmbedding.id : IsEmbedding fun x : E => (x, (0 : F)))), ?_⟩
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

variable [ChartedSpace (E × F) B] [ChartedSpace E A] {n : ℕ}

omit [ChartedSpace E A] in
/-- **Comparison of two normal charts**: if the orientation of `B` is in the normal chart `e` the
product of the orientation `s` of `E` and an orientation `t` of `F`, and in the normal chart `e'`
the product of `s'` and `t`, then `s` and `s'` give the same local orientation of `A` at each point
in both images. -/
theorem localOrientationEquiv_eq (he : IsNormalChart w A e) (he' : IsNormalChart w A e')
    (o : HomologicalOrientation B (E × F) n) (t : HomologicalOrientation F F (finrank ℝ F))
    (h : finrank ℝ E + finrank ℝ F = n) {s s' : HomologicalOrientation E E (finrank ℝ E)}
    (hs : ∀ x y, CupOriented h (s x) (t y) (o.comap he.isOpenEmbedding (x, y)))
    (hs' : ∀ x y, CupOriented h (s' x) (t y) (o.comap he'.isOpenEmbedding (x, y)))
    (z : ∀ a : A, LocalOrientation A a (finrank ℝ E)) {u u' : E}
    (hu : he.zeroChart u = he'.zeroChart u')
    (hz : he.isOpenEmbedding_zeroChart.localOrientationEquiv u _ (s u) = z (he.zeroChart u)) :
    he'.isOpenEmbedding_zeroChart.localOrientationEquiv u' _ (s' u') = z (he'.zeroChart u') := by
  have hu₀ : e (u, 0) = e' (u', 0) := congrArg Subtype.val hu
  -- a product of balls on which the transition map is defined
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
    ((he'.isOpenEmbedding.isOpen_range.preimage e.continuous).mem_nhds
      (show e (u, 0) ∈ range e' from hu₀ ▸ mem_range_self _))
  let U : TopologicalSpace.Opens E := ⟨Metric.ball u r, Metric.isOpen_ball⟩
  let D : TopologicalSpace.Opens F := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  let iU : C(U, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let iD : C(D, F) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiU : IsOpenEmbedding iU := U.isOpenEmbedding'
  have hiD : IsOpenEmbedding iD := D.isOpenEmbedding'
  let u₀ : U := ⟨u, Metric.mem_ball_self hr⟩
  let d₀ : D := ⟨0, Metric.mem_ball_self hr⟩
  have hi (p : U × D) : e (iU p.1, iD p.2) ∈ range e' := hrV (by
    rw [← ball_prod_same]
    exact ⟨p.1.2, p.2.2⟩)
  -- the transition map
  let g : C(U × D, E × F) :=
    ⟨fun p => he'.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨e (iU p.1, iD p.2), hi p⟩, by
      fun_prop⟩
  have hg (p : U × D) : e' (g p) = e (iU p.1, iD p.2) :=
    congrArg Subtype.val (he'.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨e (iU p.1, iD p.2), hi p⟩)
  have hgi : e' ∘ g = e ∘ (iU.prodMap iD) := funext hg
  have hgo : IsOpenEmbedding g := .of_comp _ he'.isOpenEmbedding
    (hgi ▸ he.isOpenEmbedding.comp (hiU.prodMap hiD))
  have hg₂ (p : U × D) : (g p).2 = 0 ↔ p.2 = d₀ := by
    rw [← he'.mem_iff, hg, he.mem_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  -- its restriction to the first factor
  let γ : C(U, E) := ⟨fun x => (g (x, d₀)).1, by fun_prop⟩
  have hgγ (x : U) : g (x, d₀) = (γ x, 0) := Prod.ext rfl ((hg₂ _).2 rfl)
  have hγz : he'.zeroChart ∘ γ = he.zeroChart ∘ iU := funext fun x => Subtype.ext (by
    change e' (γ x, 0) = e (x, 0)
    rw [← hgγ, hg]
    rfl)
  have hγo : IsOpenEmbedding γ := .of_comp _ he'.isOpenEmbedding_zeroChart
    (hγz ▸ he.isOpenEmbedding_zeroChart.comp hiU)
  have hγu : γ u₀ = u' :=
    he'.isOpenEmbedding_zeroChart.injective ((congrFun hγz u₀).trans hu)
  have hgu : g (u₀, d₀) = (u', 0) := by rw [hgγ, hγu]
  -- the transition map is homotopic to `γ × 1`
  obtain ⟨G, hG₀, hG₁, hG⟩ := he.exists_homotopy
  obtain ⟨G', hG₀', hG₁', hG'⟩ := he'.exists_homotopy
  have hγi {x : U} (h : γ x = u') : x = u₀ := hγo.injective (h.trans hγu.symm)
  let T : C(I × D, D) := ⟨fun p => ⟨(p.1 : ℝ) • (p.2 : F), by
      have h₁ : ‖(p.2 : F)‖ < r := mem_ball_zero_iff.1 p.2.2
      refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ h₁)
      rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) p.1.2.2⟩, by fun_prop⟩
  let m₁ : C(U × D, E × F) := ⟨fun p => ((g p).1, w (e (iU p.1, iD p.2))), by fun_prop⟩
  let m₂ : C(U × D, E × F) := ⟨fun p => (γ p.1, w (e (iU p.1, iD p.2))), by fun_prop⟩
  let K₁ : m₁.Homotopy g := {
    toFun := fun q => ((g q.2).1, G' (q.1, g q.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Prod.ext rfl ((hG₀' _).trans (congrArg w (hg p)))
    map_one_left := fun p => Prod.ext rfl (hG₁' _) }
  let K₂ : m₂.Homotopy m₁ := {
    toFun := fun q => ((g (q.2.1, T (q.1, q.2.2))).1, w (e (iU q.2.1, iD q.2.2)))
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Prod.ext (congrArg (fun d => (g (p.1, d)).1)
      (Subtype.ext (zero_smul ℝ (p.2 : F)))) rfl
    map_one_left := fun p => Prod.ext (congrArg (fun d => (g (p.1, d)).1)
      (Subtype.ext (one_smul ℝ (p.2 : F)))) rfl }
  let K₃ : m₂.Homotopy (γ.prodMap iD) := {
    toFun := fun q => (γ q.2.1, G (q.1, (iU q.2.1, iD q.2.2)))
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Prod.ext rfl (hG₀ _)
    map_one_left := fun p => Prod.ext rfl (hG₁ _) }
  have hw {p : U × D} (h : w (e (iU p.1, iD p.2)) = 0) : p.2 = d₀ :=
    Subtype.ext (hG 0 (iU p.1, iD p.2) ((hG₀ _).trans h))
  have hK₁ (τ : I) (p : U × D) (hp : K₁ (τ, p) = (u', 0)) : p = (u₀, d₀) :=
    hgo.injective ((Prod.ext (congrArg Prod.fst hp : (g p).1 = u')
      (hG' τ _ (congrArg Prod.snd hp)) : g p = (u', 0)).trans hgu.symm)
  have hK₂ (τ : I) (p : U × D) (hp : K₂ (τ, p) = (u', 0)) : p = (u₀, d₀) := by
    have h₁ : p.2 = d₀ := hw (congrArg Prod.snd hp)
    refine Prod.ext (hγi ?_) h₁
    have h₂ : (g (p.1, T (τ, p.2))).1 = u' := congrArg Prod.fst hp
    rwa [h₁, show T (τ, d₀) = d₀ from Subtype.ext (smul_zero _)] at h₂
  have hK₃ (τ : I) (p : U × D) (hp : K₃ (τ, p) = (u', 0)) : p = (u₀, d₀) :=
    Prod.ext (hγi (congrArg Prod.fst hp)) (Subtype.ext (hG τ _ (congrArg Prod.snd hp)))
  have hm₁ : m₁ ⁻¹' {(u', 0)} ⊆ {(u₀, d₀)} := fun p hp => hK₂ 1 p ((K₂.map_one_left p).trans hp)
  have hm₂ : m₂ ⁻¹' {(u', 0)} ⊆ {(u₀, d₀)} := fun p hp => hK₂ 0 p ((K₂.map_zero_left p).trans hp)
  have hm₀ : g ⁻¹' {(u', 0)} ⊆ {(u₀, d₀)} := fun p hp => hK₁ 1 p ((K₁.map_one_left p).trans hp)
  have hm₃ : (γ.prodMap iD) ⁻¹' {(u', 0)} ⊆ {(u₀, d₀)} :=
    fun p hp => hK₃ 1 p ((K₃.map_one_left p).trans hp)
  have H : localHomologyMap intCoeff g hm₀ n = localHomologyMap intCoeff (γ.prodMap iD) hm₃ n :=
    (localHomologyMap_eq_of_homotopy _ K₁ (fun τ p hp h => hp (hK₁ τ p h)) hm₁ hm₀ n).symm.trans
      ((localHomologyMap_eq_of_homotopy _ K₂ (fun τ p hp h => hp (hK₂ τ p h)) hm₂ hm₁ n).symm.trans
        (localHomologyMap_eq_of_homotopy _ K₃ (fun τ p hp h => hp (hK₃ τ p h)) hm₂ hm₃ n))
  -- the orientation of `E × F` pulled back in the two ways
  have h₁ : (o.comap he.isOpenEmbedding).comap (hiU.prodMap hiD) (u₀, d₀) =
      (o.comap he'.isOpenEmbedding).comap (hγo.prodMap hiD) (u₀, d₀) := by
    refine Eq.trans ?_ (comap_apply_eq_of_localHomologyMap (j := g)
      (j' := γ.prodMap iD) hgo (hγo.prodMap hiD) (o.comap he'.isOpenEmbedding) hgu
      (Prod.ext hγu rfl) hm₀ hm₃ H)
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
    exact congrArg (fun q => q (u₀, d₀)) (o.comap_congr _ _ hgi.symm)
  have h₂ := CupOriented.comap hiU hiD s t (o.comap he.isOpenEmbedding) u₀ d₀ (hs _ _)
  have h₃ := CupOriented.comap hγo hiD s' t (o.comap he'.isOpenEmbedding) u₀ d₀ (hs' _ _)
  have h₄ : s.comap hiU u₀ = s'.comap hγo u₀ := h₂.left_unique (h₁ ▸ h₃)
  -- the two orientations of `A`
  have h₅ := localOrientationEquiv_eq_of_eq (he.isOpenEmbedding_zeroChart.comp hiU)
    (he'.isOpenEmbedding_zeroChart.comp hγo) hγz.symm z
    ((localOrientationEquiv_comp_comap he.isOpenEmbedding_zeroChart hiU s u₀).trans hz)
  rw [h₄, localOrientationEquiv_comp_comap he'.isOpenEmbedding_zeroChart hγo s' u₀] at h₅
  change he'.isOpenEmbedding_zeroChart.localOrientationEquiv (γ u₀) _ (s' (γ u₀)) =
    z (he'.zeroChart (γ u₀)) at h₅
  generalize γ u₀ = v at h₅ hγu
  subst hγu
  exact h₅

end IsNormalChart

variable [ChartedSpace (E × F) B] {A : Set B} [ChartedSpace E A] {n : ℕ}

/-- **Orientations of submanifolds with a framed normal direction**: let `A` be a submanifold of an
oriented manifold `B` and `w : B → F` a map with a normal chart at each point of `A`. Then `A` is
orientable. -/
theorem nonempty_orientation_of_isNormalChart (hf : 0 < finrank ℝ F)
    (h : finrank ℝ E + finrank ℝ F = n) (o : HomologicalOrientation B (E × F) n) {w : C(B, F)}
    (hA : ∀ a : A, ∃ e : C(E × F, B), IsNormalChart w A e ∧ e (0, 0) = a) :
    Nonempty (HomologicalOrientation A E (finrank ℝ E)) := by
  obtain he | he := (finrank ℝ E).eq_zero_or_pos
  · exact nonempty_orientation_of_finrank_eq_zero he
  obtain ⟨t⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := F) (E := F) rfl
  choose e hen he₀ using hA
  choose s hs using fun a => exists_left_orientation he hf t h (o.comap (hen a).isOpenEmbedding)
  have h₀ (a : A) : (hen a).zeroChart 0 = a := Subtype.ext (he₀ a)
  choose z hz using fun a => exists_localOrientation_of_embedding
    (hen a).isOpenEmbedding_zeroChart (s a) (h₀ a)
  obtain ⟨v, -⟩ := exists_orientation_of_local (E := E) z fun a =>
    ⟨(hen a).zeroChart, (hen a).isOpenEmbedding_zeroChart, s a, ⟨0, h₀ a⟩, fun y =>
      (hen ((hen a).zeroChart y)).localOrientationEquiv_eq (hen a) o t h (hs _) (hs a) z
        (h₀ _) (hz _ z rfl)⟩
  exact ⟨v⟩

end NormalChart

end TopComb
