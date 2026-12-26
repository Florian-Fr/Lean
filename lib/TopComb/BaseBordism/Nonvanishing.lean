module

public import TopComb.BaseBordism.GysinMaps
public import TopComb.BaseBordism.NormalClasses
public import TopComb.BaseBordism.RelativeProducts
public import TauCeti.AlgebraicTopology.Sphere.Puncture
public import TauCeti.Geometry.Manifold.PontryaginThom.Basic

@[expose] public section

/-!
# The Gysin homomorphism in the top degree

Let `Y` be a closed subset of a normed space `W` of dimension `n = d + q` with Thom charts for a
class `U ∈ H^q(W, W ∖ Y; ℝ)`, `d = dim Y`, `q = dim F`. For each point `a ∈ Y` there is a class
`x ∈ Hᵈ(Y; ℝ)` that is concentrated in the component of `a`, with an image under the Gysin
homomorphism of `U` that is not zero, `TopComb.BaseBordism.exists_gysin_ne_zero`. The class `x` is
the pull back of a generator of `Hᵈ(Gᶜᵖᵗ)` along the collapse of a chart, and its image comes from
the relative product of this generator and `U` in `Hⁿ(W, W ∖ a; ℝ)`; in a Thom chart this product is
the product of the generators of the two factors.
-/

noncomputable section

open Set Topology TauCeti Module Function OnePoint
open TopComb.FramedManifolds
open scoped unitInterval

namespace TopComb.BaseBordism

section Compactification

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {d : ℕ}

/-- The class of a point in the one-point compactification of `G` restricts to a nonzero class of
the compactification. -/
theorem injective_toAbs_onePoint (hd : 2 ≤ d) :
    Injective (toAbs (k := ℝ) ({((0 : G) : OnePoint G)}ᶜ : Set (OnePoint G)) d) := by
  let e := onePointEquivSphereOfFinrankEq (ι := Fin (finrank ℝ G + 1)) (V := G) (by simp)
  let p := e ((0 : G) : OnePoint G)
  have := contractibleSpace_sphere_compl_singleton p
  have h : ({((0 : G) : OnePoint G)}ᶜ : Set (OnePoint G)) = e ⁻¹' {p}ᶜ := by
    ext x
    simp [p]
  let e' : ({((0 : G) : OnePoint G)}ᶜ : Set (OnePoint G)) ≃ₜ ({p}ᶜ : Set _) :=
    e.sets h
  have : ContractibleSpace ({((0 : G) : OnePoint G)}ᶜ : Set (OnePoint G)) := e'.contractibleSpace
  have : Subsingleton (AbsH ℝ ({((0 : G) : OnePoint G)}ᶜ : Set (OnePoint G)) (d - 1)) := by
    exact ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ _ _ _
      (by omega))
  exact injective_toAbs _ (by omega : d - 1 + 1 = d)

variable (G) in
/-- There is a nonzero class at a point of the one-point compactification of `G`. -/
theorem exists_onePoint_class_ne_zero (hd : finrank ℝ G = d) :
    ∃ s : PairH ℝ (OnePoint G) {((0 : G) : OnePoint G)}ᶜ d, s ≠ 0 := by
  subst hd
  let Φ : PairH ℝ G {0}ᶜ (finrank ℝ G) ≃ₗ[ℝ] ℝ :=
    singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
      (OpenPartialHomeomorph.refl G) (mem_univ 0)
  let i : C(G, OnePoint G) := ⟨(↑), continuous_coe⟩
  have hi : MapsTo i {0}ᶜ {((0 : G) : OnePoint G)}ᶜ := fun x hx h => hx (coe_injective h)
  obtain ⟨s, hs⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℝ) (e := i) isOpenEmbedding_coe
    isClosed_singleton (by rintro _ rfl; exact ⟨0, rfl⟩) hi
    (fun x hx h => hx (congrArg _ h)) (finrank ℝ G)).2 (Φ.symm 1)
  refine ⟨s, fun h => ?_⟩
  rw [h, map_zero] at hs
  exact one_ne_zero (Φ.symm.injective (hs.symm.trans (map_zero _).symm))

end Compactification

section Products

variable {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {d n : ℕ}

/-- **The product of the generators** of `Hᵈ(G, G ∖ 0)` and `H^q(F, F ∖ 0)` is not zero. -/
theorem relCup_ne_zero (hd : 2 ≤ d) (hF : 2 ≤ finrank ℝ F)
    {s : PairH ℝ (OnePoint G) {((0 : G) : OnePoint G)}ᶜ d} (hs : s ≠ 0)
    {u : PairH ℝ F {0}ᶜ (finrank ℝ F)} (hu : Submodule.span ℝ {u} = ⊤) (h : d + finrank ℝ F = n)
    (hZ : ∀ z ∈ ({0}ᶜ : Set (G × F)), ((z.1 : OnePoint G)) ∈ ({((0 : G) : OnePoint G)}ᶜ : Set _) ∨
      z.2 ∈ ({0}ᶜ : Set F)) :
    relCup (⟨fun z => (z.1 : OnePoint G), continuous_coe.comp continuous_fst⟩ :
        C(G × F, OnePoint G))
      ContinuousMap.snd isOpen_compl_singleton isOpen_compl_singleton hZ h s u ≠ 0 := by
  let S := OnePoint G
  let s₀ : S := ((0 : G) : OnePoint G)
  let Z : Set (S × F) := {(s₀, 0)}ᶜ
  have hZ' : ∀ z ∈ Z, z.1 ∈ ({s₀}ᶜ : Set S) ∨ z.2 ∈ ({0}ᶜ : Set F) := fun z hz => by
    by_contra h
    push Not at h
    exact hz (Prod.ext (not_not.1 h.1) (not_not.1 h.2))
  let v : PairH ℝ (S × F) Z n := relCup ContinuousMap.fst ContinuousMap.snd isOpen_compl_singleton
    isOpen_compl_singleton hZ' h s u
  have hv : v ≠ 0 := fun h₀ => by
    have h₁ : MapsTo (ContinuousMap.id (S × F)) {z | z.2 ≠ 0} Z := fun z hz h =>
      hz (congrArg Prod.snd h)
    have h₂ := pairPull_relCup (f₁ := (ContinuousMap.fst : C(S × F, S)))
      (f₂ := (ContinuousMap.snd : C(S × F, F))) isOpen_compl_singleton isOpen_compl_singleton hZ'
      h s (ContinuousMap.id (S × F)) h₁ u
    have h₃ := relCup_pairPull (f₁ := ContinuousMap.fst) (f₂ := ContinuousMap.id (S × F))
      (Z := {z : S × F | z.2 ≠ 0}) isOpen_compl_singleton isOpen_compl_singleton h s
      (A₂' := {z : S × F | z.2 ≠ 0}) (isOpen_ne_fun continuous_snd continuous_const)
      (ContinuousMap.snd : C(S × F, F)) (fun _ hz => hz) (fun _ hz => .inr hz) u
    have h₄ := relCup_eq_cupPull (f₁ := (ContinuousMap.fst : C(S × F, S)))
      isOpen_compl_singleton h s (isOpen_ne_fun continuous_snd continuous_const)
      (pairPull (ContinuousMap.snd : C(S × F, F)) (fun _ hz => hz) _ u)
    have h₅ : crossClass S u h (toAbs _ d s) = 0 := by
      refine h₄.symm.trans (h₃.trans (h₂.symm.trans ?_))
      exact (congrArg _ h₀).trans (map_zero _)
    refine hs (injective_toAbs_onePoint hd ((bijective_crossClass hF hu h).1 ?_))
    rw [h₅, map_zero, map_zero]
  let e : C(G × F, S × F) := ⟨fun z => (z.1, z.2), by fun_prop⟩
  have he : IsOpenEmbedding e := isOpenEmbedding_coe.prodMap IsOpenEmbedding.id
  have heZ : MapsTo e {0}ᶜ Z := fun z hz h => hz (Prod.ext (coe_injective (congrArg Prod.fst h))
    (show z.2 = 0 from congrArg Prod.snd h))
  intro h₀
  refine hv ((bijective_pairPull_of_isOpenEmbedding (k := ℝ) he isClosed_singleton
    (by rintro _ rfl; exact ⟨0, rfl⟩) heZ (fun z hz h => hz (congrArg e h)) n).1 ?_)
  rw [map_zero]
  exact (pairPull_relCup isOpen_compl_singleton isOpen_compl_singleton hZ' h s e heZ u).trans h₀

end Products

/-- The restriction of the product of `s` and `u ∈ H^q(X, A)` to `(X, A)`. -/
theorem pairPull_relCup_id {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {d q n : ℕ}
    {f : C(X, S)} {A₁ : Set S} (hA₁ : IsOpen A₁) {A Z : Set X} (hA : IsOpen A)
    (hZ : ∀ z ∈ Z, f z ∈ A₁ ∨ ContinuousMap.id X z ∈ A) (h : d + q = n) (s : PairH ℝ S A₁ d)
    (u : PairH ℝ X A q) (hAZ : MapsTo (ContinuousMap.id X) A Z) :
    pairPull (ContinuousMap.id X) hAZ n (relCup f (ContinuousMap.id X) hA₁ hA hZ h s u) =
      cupRel A h u (absPull f d (toAbs A₁ d s)) := by
  rw [pairPull_relCup hA₁ hA hZ h s (ContinuousMap.id X) hAZ u]
  exact (relCup_eq_cupPull hA₁ h s hA u).trans (cupPull_comp (ContinuousMap.id X) f h u _)

/-- The restriction to `E` commutes with the enlargement of the complement. -/
theorem res_pairPull_id {W : Type} [TopologicalSpace W] {A A' E : Set W} {n : ℕ}
    (hA : MapsTo (ContinuousMap.id W) Aᶜ A'ᶜ) (hE : MapsTo (ContinuousMap.id E) {z : E | z.1 ∉ A}
      {z : E | z.1 ∉ A'}) (b : PairH ℝ W A'ᶜ n) :
    res E n (pairPull (ContinuousMap.id W) hA n b) =
      pairPull (ContinuousMap.id E) hE n (res E n b) :=
  (pairPull_pairPull (inclMap E) (mapsTo_res A E) (ContinuousMap.id W) hA n b).trans
    (pairPull_pairPull (ContinuousMap.id E) hE (inclMap E) (mapsTo_res A' E) n b).symm

section PointClass

variable {W S : Type} [NormedAddCommGroup W] [TopologicalSpace S] {d q n : ℕ}
  {Y E : Set W} (hY : IsClosed Y) (hE : IsOpen E) (hYE : Y ⊆ E) (r : C(E, Y))
  (hr : ∀ z, r (inclusionMap hYE z) = z) {f : C(Y, S)} {A₁ : Set S} {a : Y}
  (hf : ∀ y, f y ∉ A₁ → y = a)

include hr hf in
theorem mem_or_mem_of_ne : ∀ z ∈ {z : E | z.1 ∉ ({(a : W)} : Set W)}, (f.comp r) z ∈ A₁ ∨
    ContinuousMap.id E z ∈ {z : E | z.1 ∉ Y} := fun z hz => by
  by_contra h₁
  push Not at h₁
  have h₂ : z.1 ∈ Y := not_not.1 h₁.2
  have h₃ : r z = ⟨z.1, h₂⟩ := hr ⟨z.1, h₂⟩
  refine hz (congrArg Subtype.val (hf ⟨z.1, h₂⟩ ?_))
  rw [← h₃]
  exact h₁.1

/-- For a map `f : Y → S` that sends only the point `a` to the complement of `A₁` the image of
`f^*s`, `s ∈ Hᵈ(S, A₁)`, under the Gysin homomorphism comes from the class of `(W, W ∖ a)` that is
near `Y` the product of `s` and `U`. -/
theorem exists_gysin_eq (hA₁ : IsOpen A₁) (h : d + q = n) (U : PairH ℝ W Yᶜ q) (s : PairH ℝ S A₁ d)
    (hYa : MapsTo (ContinuousMap.id W) Yᶜ {(a : W)}ᶜ) :
    ∃ b : PairH ℝ W {(a : W)}ᶜ n,
      gysin hY hE hYE r h U (absPull f d (toAbs A₁ d s)) = pairPull (ContinuousMap.id W) hYa n b ∧
      res E n b = relCup (f.comp r) (ContinuousMap.id E) hA₁
        (hY.isOpen_compl.preimage continuous_subtype_val : IsOpen {z : E | z.1 ∉ Y})
        (mem_or_mem_of_ne hYE r hr hf) h s (res E q U) := by
  have hY' : IsOpen {z : E | z.1 ∉ Y} := hY.isOpen_compl.preimage continuous_subtype_val
  have haE : ({(a : W)} : Set W) ⊆ E := singleton_subset_iff.2 (hYE a.2)
  have hZ := mem_or_mem_of_ne hYE r hr hf
  have h₁ : MapsTo (ContinuousMap.id E) {z : E | z.1 ∉ Y} {z : E | z.1 ∉ ({(a : W)} : Set W)} :=
    fun z hz => hYa hz
  have h₃ := pairPull_relCup_id hA₁ hY' hZ h s (res E q U) h₁
  obtain ⟨b, hb⟩ := (bijective_res (k := ℝ) isClosed_singleton hE haE n).2
    (relCup (f.comp r) (ContinuousMap.id E) hA₁ hY' hZ h s (res E q U))
  have h₂ : res E n (pairPull (ContinuousMap.id W) hYa n b) =
      pairPull (ContinuousMap.id E) h₁ n (res E n b) := res_pairPull_id hYa h₁ b
  refine ⟨b, (bijective_res (k := ℝ) hY hE hYE n).1 ?_, hb⟩
  refine (res_gysin hY hE hYE r h U _).trans (Eq.trans ?_ h₂.symm)
  refine Eq.trans ?_ (h₃.symm.trans (congrArg (pairPull (ContinuousMap.id E) h₁ n) hb.symm))
  exact congrArg _ (absPull_absPull _ _ _ _)

end PointClass

variable {W G F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {d n : ℕ}

section ChartProduct

variable {S : Type} [TopologicalSpace S] {i : C(G, S)} {A₁ : Set S} (hA₁ : IsOpen A₁)
  {E Y : Set W} (hY' : IsOpen {z : E | z.1 ∉ Y}) {a : W} {f : C(E, S)}

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ G] in
/-- **The product in a Thom chart**: in a chart `e : G × F → E` with `f(e(x, 0)) = i(x)` the product
of `s ∈ Hᵈ(S, A₁)` and `U` is the product of the classes `s` and `U|_{0 × F}` of the two factors. -/
theorem pairPull_chart_relCup {q : ℕ} (e : C(G × F, E)) (hf : ∀ x, f (e (x, 0)) = i x)
    (he : ∀ z, (e z : W) ∈ Y ↔ z.2 = 0) (hi : ∀ x, i x ∉ A₁ → x = 0)
    (he₀ : MapsTo e {0}ᶜ {z : E | z.1 ∉ ({a} : Set W)})
    (hZ : ∀ z ∈ {z : E | z.1 ∉ ({a} : Set W)}, f z ∈ A₁ ∨
      ContinuousMap.id E z ∈ {z : E | z.1 ∉ Y}) (h : d + q = n) (s : PairH ℝ S A₁ d)
    (U : PairH ℝ E {z : E | z.1 ∉ Y} q)
    (hf₀ : MapsTo (e.comp ⟨fun y : F => (0, y), by fun_prop⟩) {0}ᶜ {z : E | z.1 ∉ Y})
    (hZ' : ∀ z ∈ ({0}ᶜ : Set (G × F)), i z.1 ∈ A₁ ∨ z.2 ∈ ({0}ᶜ : Set F)) :
    pairPull e he₀ n (relCup f (ContinuousMap.id E) hA₁ hY' hZ h s U) =
      relCup (i.comp ContinuousMap.fst) (ContinuousMap.snd : C(G × F, F)) hA₁
        isOpen_compl_singleton hZ' h s
        (pairPull (e.comp ⟨fun y : F => (0, y), by fun_prop⟩) hf₀ q U) := by
  let f₀ : C(F, E) := e.comp ⟨fun y : F => (0, y), by fun_prop⟩
  let H₁ : (f.comp e).Homotopy (i.comp (ContinuousMap.fst : C(G × F, G))) :=
    { toFun := fun z => f (e (z.2.1, (1 - (z.1 : ℝ)) • z.2.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        change f (e (z.1, (1 - (0 : ℝ)) • z.2)) = f (e z)
        rw [sub_zero, one_smul]
      map_one_left := fun z => by
        change f (e (z.1, (1 - (1 : ℝ)) • z.2)) = i z.1
        rw [sub_self, zero_smul, hf] }
  let H₂ : ((ContinuousMap.id E).comp e).Homotopy (f₀.comp ContinuousMap.snd) :=
    { toFun := fun z => e ((1 - (z.1 : ℝ)) • z.2.1, z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        change e ((1 - (0 : ℝ)) • z.1, z.2) = e z
        rw [sub_zero, one_smul]
      map_one_left := fun z => by
        change e ((1 - (1 : ℝ)) • z.1, z.2) = e (0, z.2)
        rw [sub_self, zero_smul] }
  have hH (t : I) : ∀ z ∈ ({0}ᶜ : Set (G × F)), H₁ (t, z) ∈ A₁ ∨
      H₂ (t, z) ∈ {z : E | z.1 ∉ Y} := fun z hz => by
    by_cases hz₂ : z.2 = 0
    · refine .inl ?_
      have h₃ : H₁ (t, z) = i z.1 := by
        change f (e (z.1, (1 - (t : ℝ)) • z.2)) = i z.1
        rw [hz₂, smul_zero, hf]
      rw [h₃]
      by_contra h₂
      exact hz (Prod.ext (hi _ h₂) hz₂)
    · exact .inr fun h₂ => hz₂ ((he ((1 - (t : ℝ)) • z.1, z.2)).1 h₂)
  refine (pairPull_relCup hA₁ hY' hZ h s e he₀ U).trans ?_
  refine (relCup_eq_of_homotopy (f₁ := f.comp e) (f₂ := (ContinuousMap.id E).comp e) hA₁ hY'
    (fun x hx => hZ _ (he₀ hx)) h s H₁ H₂ hH
    (fun z hz => (hZ' z hz).imp_right fun h₂ => hf₀ h₂) U).trans ?_
  exact (relCup_pairPull (f₁ := i.comp ContinuousMap.fst) (f₂ := ContinuousMap.snd) hA₁ hY' h s
    isOpen_compl_singleton f₀ hf₀ hZ' U).symm

end ChartProduct

/-- **The Gysin homomorphism is not zero in the top degree** on classes concentrated in one
component: for `a ∈ Y` there is a class `x ∈ Hᵈ(Y; ℝ)` with `ξ(x_!) ≠ 0`, for each nonzero
functional `ξ` on `Hⁿ(W, W ∖ Q; ℝ)`, `Q` a bounded star convex set with `Y ⊆ Q`, that is zero on
each space over `Y` that does not meet the component of `a`. -/
theorem exists_gysin_ne_zero {Y : Set W} {U : PairH ℝ W Yᶜ (finrank ℝ F)}
    {u : PairH ℝ F {0}ᶜ (finrank ℝ F)} (hu : Submodule.span ℝ {u} = ⊤) (hd : 2 ≤ d)
    (hF : 2 ≤ finrank ℝ F) (hG : finrank ℝ G = d) (hW : finrank ℝ W = n)
    (h : d + finrank ℝ F = n) (a : Y)
    (hch : ∀ N ∈ 𝓝 (a : W), ∃ (e : C(G × F, W)) (w : W → F), IsThomChart Y U u e w ∧ e (0, 0) = a ∧
      ∀ z, e z ∈ N) {E : Set W} (hY : IsClosed Y) (hE : IsOpen E) (hYE : Y ⊆ E) (r : C(E, Y))
    (hr : ∀ z, r (inclusionMap hYE z) = z) {Q : Set W} (hYQ : Y ⊆ Q) (hQ : StarConvex ℝ (a : W) Q)
    (hQb : Bornology.IsBounded Q) {ξ : PairH ℝ W Qᶜ n →ₗ[ℝ] ℝ} (hξ : ξ ≠ 0) :
    ∃ x : AbsH ℝ Y d, ξ (pairPull (ContinuousMap.id W) (mapsTo_id_compl hYQ) n
        (gysin hY hE hYE r h U x)) ≠ 0 ∧
      ∀ (T : Type) [TopologicalSpace T] (f : C(T, Y)), (∀ t, f t ∉ connectedComponent a) →
        absPull f d x = 0 := by
  obtain ⟨e, w, he, he₀, heE⟩ := hch E (hE.mem_nhds (hYE a.2))
  obtain ⟨s, hs⟩ := exists_onePoint_class_ne_zero G hG
  let S := OnePoint G
  let s₀ : S := ((0 : G) : OnePoint G)
  -- the collapse of the chart
  let q : C(Y, S) := ⟨onePointCollapse he.zeroChart id,
    continuous_onePointCollapse he.isOpenEmbedding_zeroChart isProperMap_id⟩
  have hq (x : G) : q (he.zeroChart x) = (x : S) :=
    onePointCollapse_apply he.isOpenEmbedding_zeroChart.injective _ x
  have hqa (y : Y) (hy : q y = s₀) : y = a := by
    by_cases h₁ : y ∈ range he.zeroChart
    · obtain ⟨x, rfl⟩ := h₁
      have h₂ : x = 0 := coe_injective ((hq x).symm.trans hy)
      exact Subtype.ext ((congrArg (fun x : G => e (x, 0)) h₂).trans he₀)
    · exact absurd ((onePointCollapse_of_notMem_range h₁).symm.trans hy) (infty_ne_coe _)
  have hqa' (y : Y) (hy : q y ∉ ({s₀}ᶜ : Set S)) : y = a := hqa y (not_not.1 hy)
  -- the class at the point `a`
  have hYa : MapsTo (ContinuousMap.id W) Yᶜ {(a : W)}ᶜ := fun z hz h₁ => hz (by
    rw [show z = a from h₁]
    exact a.2)
  obtain ⟨b, hx, hb⟩ := exists_gysin_eq hY hE hYE r hr (f := q) hqa' isOpen_compl_singleton h U s
    hYa
  -- the class in the Thom chart
  have hbn : b ≠ 0 := fun hb₀ => by
    let eE : C(G × F, E) := ⟨fun z => ⟨e z, heE z⟩, by fun_prop⟩
    have heE₀ : MapsTo eE {0}ᶜ {z : E | z.1 ∉ ({(a : W)} : Set W)} := fun z hz h₁ =>
      hz (he.isOpenEmbedding.injective (Eq.trans h₁ he₀.symm))
    let f₀ : C(F, E) := eE.comp ⟨fun y : F => (0, y), by fun_prop⟩
    have hf₀ : MapsTo f₀ {0}ᶜ {z : E | z.1 ∉ Y} := fun y hy h₁ => hy ((he.mem_iff _).1 h₁)
    let i : C(G, S) := ⟨(↑), continuous_coe⟩
    have hi (x : G) (hx : i x ∉ ({s₀}ᶜ : Set S)) : x = 0 := coe_injective (not_not.1 hx)
    have hZ' : ∀ z ∈ ({0}ᶜ : Set (G × F)), i z.1 ∈ ({s₀}ᶜ : Set S) ∨ z.2 ∈ ({0}ᶜ : Set F) :=
      fun z hz => by
        by_contra h₂
        push Not at h₂
        exact hz (Prod.ext (hi _ h₂.1) (not_not.1 h₂.2))
    have h₁ := pairPull_chart_relCup (i := i) isOpen_compl_singleton
      (hY.isOpen_compl.preimage continuous_subtype_val) eE
      (fun x => (congrArg q (hr (he.zeroChart x))).trans (hq x)) he.mem_iff hi heE₀
      (mem_or_mem_of_ne hYE r hr hqa') h s (res E _ U) hf₀ hZ'
    obtain ⟨hf, c, hc, hcu⟩ := he.exists_pos
    have h₄ : pairPull f₀ hf₀ _ (res E _ U) = c • u := (pairPull_pairPull _ _ _ _ _ U).trans hcu
    rw [h₄, map_smul, ← hb, hb₀, map_zero, map_zero] at h₁
    exact smul_ne_zero hc.ne' (relCup_ne_zero hd hF hs hu h hZ') h₁.symm
  refine ⟨absPull q d (toAbs _ d s), ?_, ?_⟩
  · have hQa := mapsTo_id_compl (singleton_subset_iff.2 (hYQ a.2) : ({(a : W)} : Set W) ⊆ Q)
    have h₁ := bijective_pairPull_starConvex (k := ℝ) hQ (hYQ a.2) hQb hQa n
    rw [hx, pairPull_pairPull]
    subst hW
    let Φ : PairH ℝ W {(a : W)}ᶜ (finrank ℝ W) ≃ₗ[ℝ] ℝ :=
      singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
        (OpenPartialHomeomorph.refl W) (mem_univ (a : W))
    intro h₀
    refine hξ (LinearMap.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := h₁.2 y
    have h₂ : y = (Φ y / Φ b) • b := Φ.injective (by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ((map_ne_zero_iff Φ Φ.injective).2 hbn)])
    rw [h₂, map_smul, map_smul]
    exact (congrArg _ h₀).trans (smul_zero _)
  · intro T _ f hf
    have h₁ : MapsTo (q.comp f) univ {s₀}ᶜ := fun t _ h₁ =>
      hf t (hqa _ h₁ ▸ mem_connectedComponent)
    have h₂ : pairPull (k := ℝ) (A := ∅) (q.comp f) (fun t _ => h₁ (mem_univ t)) d = 0 :=
      pairPull_eq_zero _ (fun t => h₁ (mem_univ t)) d
    rw [absPull_absPull, ← toAbs_pairPull (A := ∅) (q.comp f) (fun t _ => h₁ (mem_univ t)) d s, h₂,
      LinearMap.zero_apply, map_zero]

end TopComb.BaseBordism
