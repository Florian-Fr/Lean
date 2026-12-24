module

public import TopComb.TransformationGroups.BundleExercises.BorelBundles
public import TopComb.TransformationGroups.BundleExercises.UniversalTwistedBundles

/-!
# The Borel construction and classifying spaces

Let `Γ` be a compact Lie group and `E → B` a universal `(Γ, G)`-bundle, `B = B(Γ, G)`. A classifying
map `u : EΓ ×_Γ B(Γ, G) → BG` of the bundle `EΓ ×_Γ E → EΓ ×_Γ B` represents the transformation
`[X, B(Γ, G)]_Γ → [EΓ ×_Γ X, BG]` which sends the class of a bundle to the class of its Borel
construction. By Proposition I.(8.19) it corresponds to a homotopy equivalence
`γ = (p, u) : EΓ ×_Γ B(Γ, G) → BΓ × BG` over `BΓ`, whose inverse is the map `J` of (8.15.1). This is
(8.22), Exercise 9 (iii), of Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987).

* `ClassifiesBorel h u`: `u` is a classifying map of the Borel construction of the bundle;
* `ClassifiesBorel.homotopic_comp`: the value of the transformation on a classifying map;
* `ClassifiesBorel.exists_fiberHomotopyEquiv`: `γ` is a fibre homotopy equivalence with inverse `J`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function TauCeti

namespace TopComb

open TwistedBundle MilnorJoin

section Classify

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] [TopologicalSpace E'] [TopologicalSpace B'] [MulAction G E'] [MulAction Γ E']
  [MulAction Γ B'] {p : E → B} {p' : E' → B'}

/-- The map `u : EΓ ×_Γ B → BG` is a classifying map of the principal `G`-bundle
`EΓ ×_Γ E → EΓ ×_Γ B`: it is covered by a `G`-map `EΓ ×_Γ E → EG`. -/
def ClassifiesBorel (_h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (u : C(BorelComparison.P Γ B, Base G)) : Prop :=
  ∃ U : C(BorelComparison.P Γ E, MilnorJoin G),
    (∀ (g : G) (e : MilnorJoin Γ) (x : E),
      U (BalancedProduct.mk Γ e (g • x)) = g • U (BalancedProduct.mk Γ e x)) ∧
    ∀ (e : MilnorJoin Γ) (x : E),
      proj G (U (BalancedProduct.mk Γ e x)) = u (BalancedProduct.mk Γ e (p x))

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ]
  {h : IsTwistedBundle (1 : Γ →* MulAut G) p} {h' : IsTwistedBundle (1 : Γ →* MulAut G) p'}

/-- The Borel construction of a numerable `(Γ, G)`-bundle has a classifying map. -/
theorem IsTwistedBundle.IsNumerable.exists_classifiesBorel (hn : h.IsNumerable) :
    ∃ u, ClassifiesBorel h u := by
  let := borelStructureAction h.twist
  obtain ⟨-, hc, U, hU⟩ := isNumerable_borelBundle h hn
  have hq := hc.isOpenQuotientMap.isQuotientMap
  have hf : FactorsThrough ((proj G).comp U) (BorelComparison.map h.projMap) := by
    intro x y hxy
    obtain ⟨g, rfl⟩ := hc.exists_smul_eq hxy
    exact ((congrArg (proj G) (hU g _)).trans (Quotient.sound (mem_orbit _ g))).symm
  exact ⟨hq.lift _ hf, U, fun g e x => hU g (BalancedProduct.mk Γ e x),
    fun e x => (ContinuousMap.congr_fun (hq.lift_comp _ hf) (BalancedProduct.mk Γ e x)).symm⟩

/-- Two classifying maps of the Borel construction are homotopic. -/
theorem ClassifiesBorel.homotopic (hn : h.IsNumerable)
    {u v : C(BorelComparison.P Γ B, Base G)} (hu : ClassifiesBorel h u)
    (hv : ClassifiesBorel h v) : u.Homotopic v := by
  let := borelStructureAction h.twist
  obtain ⟨U, hU, hUu⟩ := hu
  obtain ⟨V, hV, hVv⟩ := hv
  obtain ⟨-, hc, -⟩ := isNumerable_borelBundle h hn
  have hU' (g : G) (z : BorelComparison.P Γ E) : U (g • z) = g • U z := by
    obtain ⟨z⟩ := z
    exact hU g z.1 z.2
  have hV' (g : G) (z : BorelComparison.P Γ E) : V (g • z) = g • V z := by
    obtain ⟨z⟩ := z
    exact hV g z.1 z.2
  obtain ⟨H⟩ := equivariant_homotopy hU' hV'
  let Q : C(unitInterval × BorelComparison.P Γ E, unitInterval × BorelComparison.P Γ B) :=
    (ContinuousMap.id _).prodMap (BorelComparison.map h.projMap)
  have hQ : IsQuotientMap Q := (IsOpenQuotientMap.id.prodMap hc.isOpenQuotientMap).isQuotientMap
  have hf : FactorsThrough ((proj G).comp H.toContinuousMap) Q := by
    rintro ⟨t, x⟩ ⟨s, y⟩ hxy
    obtain rfl : t = s := congrArg Prod.fst hxy
    obtain ⟨g, rfl⟩ := hc.exists_smul_eq (congrArg Prod.snd hxy)
    exact ((congrArg (proj G) (H.prop' t g _)).trans (Quotient.sound (mem_orbit _ g))).symm
  have hl (t : unitInterval) (e : MilnorJoin Γ) (x : E) :
      hQ.lift _ hf (t, BalancedProduct.mk Γ e (p x)) =
        proj G (H (t, BalancedProduct.mk Γ e x)) :=
    ContinuousMap.congr_fun (hQ.lift_comp _ hf) (t, BalancedProduct.mk Γ e x)
  refine ⟨⟨hQ.lift _ hf, fun z => ?_, fun z => ?_⟩⟩
  all_goals
    obtain ⟨z⟩ := z
    obtain ⟨x, hx⟩ := h.principal.isOpenQuotientMap.surjective z.2
    obtain ⟨e, b⟩ := z
    obtain rfl : p x = b := hx
  · exact ((hl 0 e x).trans (congrArg (proj G) (H.apply_zero _))).trans (hUu e x)
  · exact ((hl 1 e x).trans (congrArg (proj G) (H.apply_one _))).trans (hVv e x)

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] in
/-- If `u` classifies the Borel construction of `E' → B'` and `φ` is a bundle map from `E → B` to
`E' → B'`, then `u ∘ (EΓ ×_Γ φ)` classifies the Borel construction of `E → B`. -/
theorem ClassifiesBorel.comp {u : C(BorelComparison.P Γ B', Base G)} (hu : ClassifiesBorel h' u)
    (φ : TwistedBundleMap Γ G p p') :
    ClassifiesBorel h (u.comp (BorelComparison.map φ.baseMap)) := by
  obtain ⟨U, hU, hUu⟩ := hu
  refine ⟨U.comp (BorelComparison.map φ.totalMap), fun g e x => ?_, fun e x => ?_⟩
  · exact (congrArg (fun y => U (BalancedProduct.mk Γ e y)) (φ.map_left g x)).trans (hU g e _)
  · exact (hUu e _).trans (congrArg (fun y => u (BalancedProduct.mk Γ e y)) (φ.proj x))

/-- **The transformation on classifying spaces** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 9 (iii)). Let `u` classify the Borel construction of `E' → B'`. The transformation
`[f] ↦ [u ∘ (EΓ ×_Γ f)]` sends the class of the base map of a bundle map from `E → B` to `E' → B'`
to the class of the classifying maps of the Borel construction of `E → B`. -/
theorem ClassifiesBorel.homotopic_comp (hn : h.IsNumerable)
    {u : C(BorelComparison.P Γ B', Base G)} (hu : ClassifiesBorel h' u)
    (φ : TwistedBundleMap Γ G p p') {v : C(BorelComparison.P Γ B, Base G)}
    (hv : ClassifiesBorel h v) : v.Homotopic (u.comp (BorelComparison.map φ.baseMap)) :=
  hv.homotopic hn (hu.comp φ)

end Classify

/-! ### The inverse of the comparison -/

section Fibrewise

variable {X Y Z B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace B] {a : C(X, B)} {b : C(Y, B)} {c : C(Z, B)}

/-- A right inverse of a fibre homotopy equivalence, up to homotopy over the base, is an inverse. -/
theorem exists_fiberHomotopyEquiv_of_right_inverse (v : FiberHomotopyEquiv a b) (s : C(Y, X))
    (hs : a.comp s = b)
    (h : (v.toFun.comp s).HomotopicWith (.id Y) fun f => b.comp f = b) :
    ∃ w : FiberHomotopyEquiv a b, w.toFun = v.toFun ∧ w.invFun = s := by
  obtain ⟨H⟩ := h
  obtain ⟨L⟩ := v.left_inv
  have h1 (t) (y : Y) : a (L (t, s y)) = b y :=
    (ContinuousMap.congr_fun (L.prop' t) (s y)).trans (ContinuousMap.congr_fun hs y)
  have h2 (t) (y : Y) : a (v.invFun (H (t, y))) = b y :=
    (ContinuousMap.congr_fun v.comp_invFun _).trans (ContinuousMap.congr_fun (H.prop' t) y)
  have hsv : s.HomotopicWith v.invFun fun f => a.comp f = b :=
    ContinuousMap.HomotopicWith.trans (g := v.invFun.comp (v.toFun.comp s))
      (.symm ⟨⟨L.toHomotopy.comp (.refl s), fun t => ContinuousMap.ext (h1 t)⟩⟩)
      ⟨⟨(ContinuousMap.Homotopy.refl v.invFun).comp H.toHomotopy,
        fun t => ContinuousMap.ext (h2 t)⟩⟩
  obtain ⟨K⟩ := hsv
  refine ⟨⟨v.toFun, s, v.comp_toFun, hs, ?_, ⟨H⟩⟩, rfl, rfl⟩
  refine ContinuousMap.HomotopicWith.trans (g := v.invFun.comp v.toFun)
    ⟨⟨K.toHomotopy.comp (.refl v.toFun), fun t => ContinuousMap.ext fun x => ?_⟩⟩ v.left_inv
  exact (ContinuousMap.congr_fun (K.prop' t) (v.toFun x)).trans
    (ContinuousMap.congr_fun v.comp_toFun x)

end Fibrewise

universe u

variable {Γ G E B : Type u} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] {p : E → B} [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  {h : IsTwistedBundle (1 : Γ →* MulAut G) p}

/-- Restricted along `J`, a classifying map of the Borel construction is homotopic to the projection
`BΓ × BG → BG`. -/
theorem ClassifiesBorel.comp_homotopic_snd {u : C(BorelComparison.P Γ B, Base G)}
    (hu : ClassifiesBorel h u) (F : C(MilnorJoin G, E)) (j : C(Base G, B))
    (he : ∀ (g : G) x, F (g • x) = g • F x) (hi : ∀ (γ : Γ) x, γ • F x = F x)
    (hj : ∀ x, j (proj G x) = p (F x)) (s : C(Base Γ × Base G, BorelComparison.P Γ B))
    (hs : ∀ e b, s (proj Γ e, b) = BalancedProduct.mk Γ e (j b)) :
    (u.comp s).Homotopic ContinuousMap.snd := by
  obtain ⟨U, hU, hUu⟩ := hu
  let := sndFactorAction G (Base Γ) (MilnorJoin G)
  have hΓ : IsOpenQuotientMap (proj Γ) := isOpenQuotientMap_quotientMk
  have hG : IsOpenQuotientMap (proj G) := isOpenQuotientMap_quotientMk
  let q : C(MilnorJoin Γ × MilnorJoin G, Base Γ × MilnorJoin G) := (proj Γ).prodMap (.id _)
  have hq : IsQuotientMap q := (hΓ.prodMap IsOpenQuotientMap.id).isQuotientMap
  let L : C(MilnorJoin Γ × MilnorJoin G, MilnorJoin G) :=
    ⟨fun z => U (BalancedProduct.mk Γ z.1 (F z.2)), U.continuous.comp
      (continuous_quotient_mk'.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd)))⟩
  have hL : FactorsThrough L q := by
    rintro ⟨e, x⟩ ⟨e', x'⟩ hxy
    obtain rfl : x = x' := congrArg Prod.snd hxy
    obtain ⟨γ, rfl⟩ := Quotient.exact (congrArg Prod.fst hxy : proj Γ e = proj Γ e')
    refine congrArg U ?_
    nth_rw 1 [← hi γ x]
    exact Quotient.sound (mem_orbit (e', F x) γ)
  let W := hq.lift L hL
  have hW (e : MilnorJoin Γ) (x : MilnorJoin G) :
      W (proj Γ e, x) = U (BalancedProduct.mk Γ e (F x)) :=
    ContinuousMap.congr_fun (hq.lift_comp L hL) (e, x)
  have hWG (g : G) (z : Base Γ × MilnorJoin G) : W (g • z) = g • W z := by
    obtain ⟨⟨e⟩, x⟩ := z
    refine (hW e (g • x)).trans (.trans ?_ (congrArg (g • ·) (hW e x)).symm)
    rw [he]
    exact hU g e (F x)
  obtain ⟨H⟩ := equivariant_homotopy (g := (ContinuousMap.snd : C(Base Γ × MilnorJoin G, _)))
    hWG fun _ _ => rfl
  let Q : C(unitInterval × Base Γ × MilnorJoin G, unitInterval × Base Γ × Base G) :=
    (ContinuousMap.id _).prodMap ((ContinuousMap.id _).prodMap (proj G))
  have hQ : IsQuotientMap Q :=
    (IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap hG)).isQuotientMap
  have hf : FactorsThrough ((proj G).comp H.toContinuousMap) Q := by
    rintro ⟨t, a, x⟩ ⟨t', a', x'⟩ hxy
    obtain rfl : t = t' := congrArg Prod.fst hxy
    obtain rfl : a = a' := congrArg (fun z => z.2.1) hxy
    obtain ⟨g, rfl⟩ := Quotient.exact (congrArg (fun z => z.2.2) hxy : proj G x = proj G x')
    exact ((congrArg (proj G) (H.prop' t g (a, x'))).trans (Quotient.sound (mem_orbit _ g)) :)
  have hl (t : unitInterval) (a : Base Γ) (x : MilnorJoin G) :
      hQ.lift _ hf (t, a, proj G x) = proj G (H (t, a, x)) :=
    ContinuousMap.congr_fun (hQ.lift_comp _ hf) (t, a, x)
  refine ⟨⟨hQ.lift _ hf, ?_, ?_⟩⟩
  · rintro ⟨⟨e⟩, ⟨x⟩⟩
    refine ((hl 0 (proj Γ e) x).trans (congrArg (proj G) ((H.apply_zero _).trans (hW e x)))).trans
      ((hUu e (F x)).trans (congrArg u ?_))
    rw [← hj]
    exact (hs e (proj G x)).symm
  · rintro ⟨a, ⟨x⟩⟩
    exact (hl 1 a x).trans (congrArg (proj G) (H.apply_one _))

/-- **`J` is the inverse of the comparison** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 9 (iii)). Let `j : BG → B` be the map of the base spaces given by a map `F : EG → E` which
commutes with `G` and is invariant under `Γ`, and let `J : EΓ ×_Γ BG → EΓ ×_Γ B`,
`J[e, b] = [e, j b]`, be a homotopy equivalence. For a classifying map `u` of the Borel construction
of `E → B`, the map `γ = (p, u) : EΓ ×_Γ B → BΓ × BG` is a fibre homotopy equivalence over `BΓ`, and
`J`, composed with the homeomorphism `BΓ × BG ≅ EΓ ×_Γ BG`, is an inverse of it. -/
theorem ClassifiesBorel.exists_fiberHomotopyEquiv [ContinuousSMul Γ B]
    {u : C(BorelComparison.P Γ B, Base G)}
    (hu : ClassifiesBorel h u) (F : C(MilnorJoin G, E)) (j : C(Base G, B))
    (he : ∀ (g : G) x, F (g • x) = g • F x) (hi : ∀ (γ : Γ) x, γ • F x = F x)
    (hj : ∀ x, j (proj G x) = p (F x)) :
    letI := trivialAction Γ (Base G)
    ∀ J : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) (Base G))
        (BalancedProduct Γ (MilnorJoin Γ) B),
      (∀ e b, J (BalancedProduct.mk Γ e b) = BalancedProduct.mk Γ e (j b)) →
      BorelComparison.IsComparison (BorelComparison.Classes.mk u) ∧
      ∃ γ : FiberHomotopyEquiv (BorelComparison.p Γ B)
          (ContinuousMap.fst : C(Base Γ × Base G, Base Γ)),
        γ.toFun = (BorelComparison.p Γ B).prodMk u ∧
        γ.invFun = J.toFun.comp ((trivialBorel Γ (Base G)).symm : C(_, _)) := by
  let := trivialAction Γ (Base G)
  intro J hJ
  let t := trivialBorel Γ (Base G)
  let S := t.symm.toHomotopyEquiv.trans J
  let s : C(Base Γ × Base G, BorelComparison.P Γ B) := J.toFun.comp (t.symm : C(_, _))
  have hs (e : MilnorJoin Γ) (b : Base G) : s (proj Γ e, b) = BalancedProduct.mk Γ e (j b) :=
    (congrArg J (t.symm_apply_apply (BalancedProduct.mk Γ e b))).trans (hJ e b)
  have hp : (BorelComparison.p Γ B).comp s = ContinuousMap.fst := by
    apply ContinuousMap.ext
    rintro ⟨⟨e⟩, b⟩
    exact congrArg (BorelComparison.p Γ B) (hs e b)
  let g := (BorelComparison.p Γ B).prodMk u
  obtain ⟨K⟩ := hu.comp_homotopic_snd F j he hi hj s hs
  have hK : (g.comp s).HomotopicWith (.id _)
      fun f => (ContinuousMap.fst : C(Base Γ × Base G, Base Γ)).comp f = ContinuousMap.fst := by
    refine ⟨⟨⟨ContinuousMap.prodMk (ContinuousMap.fst.comp ContinuousMap.snd) K.toContinuousMap,
      fun z => ?_, fun z => ?_⟩, fun _ => rfl⟩⟩
    · exact Prod.ext (ContinuousMap.congr_fun hp z).symm (K.apply_zero z)
    · exact Prod.ext rfl (K.apply_one z)
  have hr : (g.comp s).Homotopic (.id _) := by
    obtain ⟨H⟩ := hK
    exact ⟨H.toHomotopy⟩
  have hgS : g.Homotopic S.invFun := by
    have h1 : ((g.comp s).comp S.invFun).Homotopic ((ContinuousMap.id _).comp S.invFun) :=
      hr.comp (.refl _)
    have h2 : (g.comp (s.comp S.invFun)).Homotopic (g.comp (.id _)) :=
      .comp (.refl _) S.right_inv
    exact h2.symm.trans h1
  have hl : (s.comp g).Homotopic (.id _) :=
    (ContinuousMap.Homotopic.comp (.refl s) hgS).trans S.right_inv
  have hT := (BorelComparison.tests_iff_pair u).2 ⟨⟨g, s, hl, hr⟩, rfl⟩
  refine ⟨(BorelComparison.tests_iff_comparison _).1 hT, ?_⟩
  obtain ⟨v, hv⟩ := (BorelComparison.tests_iff_fiber u).1 hT
  obtain ⟨w, hw, hw'⟩ := exists_fiberHomotopyEquiv_of_right_inverse v s hp (by rw [hv]; exact hK)
  exact ⟨w, hw.trans hv, hw'⟩

end TopComb
