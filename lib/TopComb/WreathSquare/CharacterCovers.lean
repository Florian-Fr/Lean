module

public import TopComb.WreathSquare.TransferFrobenius
public import TopComb.WreathSquare.InfinitePower
public import TopComb.CechBorel.FixedPointModules.SignCover

/-!
# The double cover of a character

Let `G` act on a space `P` with a covering `q : P → B` of the orbit space, and let
`χ : G → {1, -1}` be a character. The double cover of `B` defined by `χ` is the orbit space of
`{1, -1} × P` for the action `g (ε, x) = (χ(g) ε, g x)`.

* `CharacterCover χ P`, `CharacterCover.isQuotientCoveringMap_proj`: the double cover;
* `CharacterCover.isQuotientCoveringMap_section`: if `χ` is not trivial, then the double cover is
  the orbit space of `P` for the kernel of `χ`;
* `Height.DoubleCover.pull_w₁_of_character`: the class of the double cover is natural;
* `Height.DoubleCover.transferRing_w₁_of_character`: the transfer of the class of a character `e` of
  the kernel of `χ` is the class of a character `f` of `G`, if `f(k) = e(k) e(s k s⁻¹)` on the
  kernel, for an involution `s` with `χ(s) = -1` and `f(s) = 1`;
* `Height.DoubleCover.pow_w₁_eq_zero_of_character`: a bound for the height of the class of `f`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology MulAction
open scoped Simplicial
open TopComb.Postnikov (pull)
open TopComb.FixedPointModules (SignProduct smul_units_comm)

namespace TopComb

/-! ### The double cover -/

/-- **The double cover of a character** `χ : G → {1, -1}` for an action of `G` on `P`: the orbit
space of `{1, -1} × P` for the action `g (ε, x) = (χ(g) ε, g x)`. -/
def CharacterCover {G : Type} [Group G] (χ : G →* ℤˣ) (P : Type) [MulAction G P] : Type :=
  orbitRel.Quotient G (SignProduct χ P)

namespace CharacterCover

variable {G P B : Type} [Group G] [TopologicalSpace P] [MulAction G P] [TopologicalSpace B]
  (χ : G →* ℤˣ)

instance : TopologicalSpace (CharacterCover χ P) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient G (SignProduct χ P)))

/-- The class of a point `(ε, x)`. -/
def mk (z : SignProduct χ P) : CharacterCover χ P := Quotient.mk (orbitRel G _) z

variable {χ}

/-- The class of the point `(ε, x)`. -/
def mk₂ (χ : G →* ℤˣ) (ε : ℤˣ) (x : P) : CharacterCover χ P := mk χ (ε, x)

omit [TopologicalSpace P] in
theorem mk_eq_iff {z z' : SignProduct χ P} : mk χ z = mk χ z' ↔ ∃ g : G, g • z' = z :=
  Quotient.eq (r := orbitRel G (SignProduct χ P))

omit [TopologicalSpace P] in
theorem mk_smul (g : G) (z : SignProduct χ P) : mk χ (g • z) = mk χ z := mk_eq_iff.2 ⟨g, rfl⟩

theorem isOpenQuotientMap_mk [ContinuousConstSMul G P] :
    IsOpenQuotientMap (mk χ : SignProduct χ P → CharacterCover χ P) :=
  MulAction.isOpenQuotientMap_quotientMk

instance : MulAction ℤˣ (CharacterCover χ P) where
  smul δ := Quotient.map' (δ • ·) fun z z' ⟨g, h⟩ ↦
    ⟨g, (smul_units_comm χ P g δ z').trans (congrArg (δ • ·) h)⟩
  one_smul := by
    rintro ⟨z⟩
    exact congrArg (mk χ) (one_smul ℤˣ z)
  mul_smul δ γ := by
    rintro ⟨z⟩
    exact congrArg (mk χ) (mul_smul δ γ z)

omit [TopologicalSpace P] in
theorem exists_mk₂ (a : CharacterCover χ P) : ∃ ε x, a = mk₂ χ ε x := by
  obtain ⟨⟨ε, x⟩⟩ := a
  exact ⟨ε, x, rfl⟩

omit [TopologicalSpace P] in
theorem mk₂_eq_iff {ε δ : ℤˣ} {x y : P} :
    mk₂ χ ε x = mk₂ χ δ y ↔ ∃ g : G, χ g * δ = ε ∧ g • y = x :=
  mk_eq_iff.trans ⟨fun ⟨g, h⟩ ↦ ⟨g, congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun ⟨g, h, h'⟩ ↦ ⟨g, Prod.ext h h'⟩⟩

omit [TopologicalSpace P] in
theorem smul_mk₂ (γ ε : ℤˣ) (x : P) : γ • mk₂ χ ε x = mk₂ χ (γ * ε) x := rfl

omit [TopologicalSpace P] in
theorem smul_mk (δ : ℤˣ) (z : SignProduct χ P) : δ • mk χ z = mk χ (δ • z) := rfl

/-- The projection of the double cover to the orbit space. -/
def proj (χ : G →* ℤˣ) {q : P → B} (hq : IsQuotientCoveringMap q G) : C(CharacterCover χ P, B) where
  toFun := Quotient.lift (fun z : SignProduct χ P ↦ q z.2) fun z z' ⟨g, h⟩ ↦ by
    rw [← h]
    exact hq.map_smul g
  continuous_toFun := (hq.continuous.comp continuous_snd).quotient_lift _

@[simp] theorem proj_mk {q : P → B} (hq : IsQuotientCoveringMap q G) (z : SignProduct χ P) :
    proj χ hq (mk χ z) = q z.2 := rfl

/-- The projection is a principal double cover. -/
theorem isQuotientCoveringMap_proj {q : P → B} (hq : IsQuotientCoveringMap q G) :
    IsQuotientCoveringMap (proj χ hq) ℤˣ := by
  have := hq.toContinuousConstSMul
  have hc : ContinuousConstSMul ℤˣ (CharacterCover χ P) := ⟨fun δ ↦
    (isOpenQuotientMap_mk.isQuotientMap.continuous_iff).2
      (isOpenQuotientMap_mk.continuous.comp (continuous_const_smul δ))⟩
  have h2 : IsOpenQuotientMap (fun z : SignProduct χ P ↦ q z.2) :=
    hq.isOpenQuotientMap.comp
      (IsOpenQuotientMap.mk (fun x ↦ ⟨(1, x), rfl⟩) continuous_snd isOpenMap_snd)
  refine { IsQuotientMap.of_comp isOpenQuotientMap_mk.continuous (proj χ hq).continuous
    h2.isQuotientMap, hc with
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro a b
    obtain ⟨ε, x, rfl⟩ := exists_mk₂ a
    obtain ⟨δ, y, rfl⟩ := exists_mk₂ b
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (show q x = q y from h)
      exact ⟨ε * χ g * δ, (smul_mk₂ _ _ _).trans (mk₂_eq_iff.2 ⟨g⁻¹, by
        rw [map_inv, Int.units_inv_eq_self, mul_assoc (ε * χ g), Int.units_mul_self, mul_one,
          mul_comm], inv_smul_eq_iff.2 hg.symm⟩)⟩
    · rintro ⟨γ, h⟩
      rw [← h]
      rfl
  · intro a
    obtain ⟨ε, x, rfl⟩ := exists_mk₂ a
    obtain ⟨U, hU, hd⟩ := hq.disjoint x
    refine ⟨mk χ '' ({ε} ×ˢ U), isOpenQuotientMap_mk.isOpenMap.image_mem_nhds
      (prod_mem_nhds (by simp) hU), ?_⟩
    rintro δ ⟨_, ⟨_, ⟨⟨ε', u⟩, ⟨h1, hu⟩, rfl⟩, rfl⟩, ⟨ε'', u'⟩, ⟨h1', hu'⟩, h⟩
    obtain rfl : ε' = ε := h1
    obtain rfl : ε'' = ε' := h1'
    obtain ⟨g, hg, hg'⟩ := mk₂_eq_iff.1 (h.symm : mk₂ χ (δ * ε'') u = mk₂ χ ε'' u')
    obtain rfl : g = 1 := hd g ⟨u, ⟨u', hu', hg'⟩, hu⟩
    rw [map_one, one_mul] at hg
    exact mul_eq_right.1 hg.symm

/-- The map `x ↦ [1, x]`. -/
def section' (χ : G →* ℤˣ) (P : Type) [TopologicalSpace P] [MulAction G P] :
    C(P, CharacterCover χ P) where
  toFun x := mk₂ χ 1 x
  continuous_toFun := continuous_quotient_mk'.comp (Continuous.prodMk_right 1)

theorem proj_section {q : P → B} (hq : IsQuotientCoveringMap q G) (x : P) :
    proj χ hq (section' χ P x) = q x := rfl

theorem section_smul (g : G) (x : P) : section' χ P (g • x) = χ g • section' χ P x := by
  refine mk₂_eq_iff.2 ⟨g, ?_, rfl⟩
  rw [mul_one, Int.units_mul_self]

/-- If the character is not trivial, then its double cover is the orbit space of `P` for the kernel
of the character. -/
theorem isQuotientCoveringMap_section {q : P → B} (hq : IsQuotientCoveringMap q G) {s : G}
    (hs : χ s = -1) : IsQuotientCoveringMap (section' χ P) χ.ker := by
  have := hq.toContinuousConstSMul
  have hc : ContinuousConstSMul χ.ker P := ⟨fun k ↦ continuous_const_smul (k : G)⟩
  have ho : IsOpenQuotientMap (section' χ P) := by
    refine ⟨fun a ↦ ?_, (section' χ P).continuous, fun U hU ↦ ?_⟩
    · obtain ⟨ε, x, rfl⟩ := exists_mk₂ a
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨x, rfl⟩
      · refine ⟨s • x, (section_smul s x).trans ?_⟩
        rw [hs]
        rfl
    · have h : section' χ P '' U = mk χ '' ({1} ×ˢ U) := by
        ext a
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(1, x), ⟨rfl, hx⟩, rfl⟩
        · rintro ⟨⟨ε, x⟩, ⟨h1, hx⟩, rfl⟩
          obtain rfl : ε = 1 := h1
          exact ⟨x, hx, rfl⟩
      rw [h]
      exact isOpenQuotientMap_mk.isOpenMap _ ((isOpen_discrete _).prod hU)
  refine { ho.isQuotientMap, hc with
    apply_eq_iff_mem_orbit := ?_
    disjoint := fun x ↦ ?_ }
  · intro x y
    constructor
    · intro h
      obtain ⟨g, h1, h2⟩ := mk₂_eq_iff.1 (h : mk₂ χ 1 x = mk₂ χ 1 y)
      exact ⟨⟨g, (mul_one _).symm.trans h1⟩, h2⟩
    · rintro ⟨k, rfl⟩
      exact (section_smul (k : G) y).trans (by rw [show χ k = 1 from k.2, one_smul])
  · obtain ⟨U, hU, hd⟩ := hq.disjoint x
    exact ⟨U, hU, fun k hk ↦ Subtype.ext (hd (k : G) hk)⟩

end CharacterCover

/-! ### The classes -/

namespace Height.DoubleCover

/-- The element of `𝔽₂` of a sign. -/
def signBit (u : ℤˣ) : F := if u = 1 then 0 else 1

theorem signBit_mul : ∀ u v : ℤˣ, signBit (u * v) = signBit u + signBit v := by decide

theorem Label.value_smul {E : Type} [MulAction ℤˣ E] (l : Label E) (u : ℤˣ) (e : E) :
    l.value (u • e) = l.value e + signBit u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
    exact (add_zero _).symm
  · exact l.flip e

/-- Two cocycles whose values on the edges differ by the differences of a function on the points
have the same class. -/
theorem cl_eq_cl {X : Type} [TopologicalSpace X] {z z' : Z (Sing X)} (b : X → F)
    (h : ∀ s, edge z s - edge z' s = b (lst s) - b (fst s)) : cl _ z = cl _ z' := by
  refine sub_eq_zero.mp ?_
  rw [← map_sub, cob]
  refine ⟨fun v ↦ b (TopCat.toSSetObj₀Equiv v), fun s ↦ ?_⟩
  have he : edge (z - z') = edge z - edge z' := by
    unfold edge
    rw [map_sub]
    exact (valC (Sing X) 1).map_sub _ _
  rw [he, Pi.sub_apply, h]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero s, TauCeti.TopCat.toSSetObj₀Equiv_δ_one s]

variable {G P B E B' E' : Type} [Group G] [TopologicalSpace P] [MulAction G P] [TopologicalSpace B]
  [TopologicalSpace E] [MulAction ℤˣ E] [TopologicalSpace B'] [TopologicalSpace E']
  [MulAction ℤˣ E'] {q : C(P, B)} (hq : IsQuotientCoveringMap q G) {p : C(E, B)}
  (hp : IsQuotientCoveringMap p ℤˣ) {p' : C(E', B')} (hp' : IsQuotientCoveringMap p' ℤˣ)

theorem singMap_eq_of_comp {X Y Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, Y')}
    {g' : C(Y', Z)} (h : ∀ x, g (f x) = g' (f' x)) (t : E₁ X) :
    (singMap g).app _ ((singMap f).app _ t) = (singMap g').app _ ((singMap f').app _ t) := by
  apply ((TopCat.of Z).toSSetObjEquiv _).injective
  ext v : 1
  exact h _

include hq in
theorem edge_surj (s : E₁ B) : ∃ t : E₁ P, (singMap q).app _ t = s :=
  IsQuotientCoveringMap.toSSet_map_app_surjective (p := TopCat.ofHom q) hq _ s

include hq in
/-- A function on `P` that is invariant for the action is defined on the orbit space. -/
theorem exists_descend {A : Type*} (f : P → A) (h : ∀ (g : G) x, f (g • x) = f x) :
    ∃ b : B → A, ∀ x, b (q x) = f x := by
  refine ⟨fun y ↦ f (hq.surjective y).choose, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp (hq.surjective (q x)).choose_spec
  exact (congrArg f hg.symm).trans (h g x)

include hq in
/-- **The class of the double cover of a character is natural.** Let `E → B` and `E' → B'` be double
covers and `v : B → B'` a map. If there are maps from `P` to `E` and to `E'` over `B` and `v` that
transform by the same character `χ` of `G`, then `v^* w₁(E') = w₁(E)`. -/
theorem pull_w₁_of_character (χ : G →* ℤˣ) (i : C(P, E)) (hi : ∀ x, p (i x) = q x)
    (hi' : ∀ (g : G) x, i (g • x) = χ g • i x) (u : C(P, E')) (v : C(B, B'))
    (hu : ∀ x, p' (u x) = v (q x)) (hu' : ∀ (g : G) x, u (g • x) = χ g • u x) :
    pull v R 1 (w₁ hp') = w₁ hp := by
  let l := chosenLabel hp
  let l' := chosenLabel hp'
  obtain ⟨b, hb⟩ := exists_descend hq (fun x ↦ l'.value (u x) - l.value (i x)) fun g x ↦ by
    rw [hi', hu', Label.value_smul, Label.value_smul, add_sub_add_right_eq_sub]
  change HomologicalComplex.homologyMap (mapC (singMap v)) 1 (cl _ (cocycle hp' l')) =
    cl _ (cocycle hp l)
  rw [map_cl]
  refine cl_eq_cl b fun s ↦ ?_
  obtain ⟨t, rfl⟩ := edge_surj hq s
  have h1 : (singMap q).app _ t = (singMap p).app _ ((singMap i).app _ t) := by
    apply ((TopCat.of B).toSSetObjEquiv _).injective
    ext w : 1
    exact (hi _).symm
  rw [edge_map, ← singMap_eq_of_comp (f := u) (g := p') hu, edge_cocycle, parity_lift, h1,
    edge_cocycle, parity_lift, ← h1, source_map, target_map, source_map, target_map, source_map,
    target_map, hb, hb]
  abel

/-- The transfer of a class of degree one, on cocycles. -/
theorem transfer_cl {z : Z (Sing E)} {z' : Z (Sing B)}
    (h : ∀ s, ∃ t, (singMap p).app _ t = s ∧
      edge z' s = edge z t + edge z ((singMap (deck hp (-1))).app _ t)) :
    transfer hp 1 (cl _ z) = cl _ z' := by
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (transferCochain hp) 1) z).trans ?_
  refine congrArg ((Cx (Sing B)).homologyπ 1)
    (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ 1 (transferCochain hp) z).trans ?_
  apply cochain_ext
  intro s
  obtain ⟨t, rfl, ht⟩ := h s
  exact (valC_transferCochain hp 1 _ t).trans ht.symm

variable {χ : G →* ℤˣ} {f : G →* ℤˣ} {e : χ.ker →* ℤˣ} {s : G}

include hq in
/-- **The transfer of the class of a character.** Let `E → B` be the double cover of a character `χ`
of `G`, and let `s` be an involution in `G` with `χ(s) = -1`. If a character `f` of `G` satisfies
`f(s) = 1` and `f(k) = e(k) e(s k s)` for a character `e` of the kernel of `χ`, then the class of
`f` is the transfer of the class of `e`. -/
theorem transferRing_w₁_of_character (hs : s * s = 1) (hχ : χ s = -1) (hfs : f s = 1)
    (hf : ∀ k k' : χ.ker, (k' : G) = s * k * s → f k = e k * e k')
    (i : C(P, E)) (hi : ∀ x, p (i x) = q x) (hi' : ∀ (g : G) x, i (g • x) = χ g • i x)
    {Z : Type} [TopologicalSpace Z] [MulAction ℤˣ Z] {r : C(Z, E)}
    (hr : IsQuotientCoveringMap r ℤˣ) (j : C(P, Z)) (hj : ∀ x, r (j x) = i x)
    (hj' : ∀ (k : χ.ker) x, j (k • x) = e k • j x)
    {D : Type} [TopologicalSpace D] [MulAction ℤˣ D] {d : C(D, B)}
    (hd : IsQuotientCoveringMap d ℤˣ) (u : C(P, D)) (hu : ∀ x, d (u x) = q x)
    (hu' : ∀ (g : G) x, u (g • x) = f g • u x) :
    transferRing hp (cls 1 (w₁ hr)) = cls 1 (w₁ hd) := by
  have := hq.toContinuousConstSMul
  let l := chosenLabel hr
  let m := chosenLabel hd
  have hl (k : χ.ker) (x : P) : l.value (j ((k : G) • x)) = l.value (j x) + signBit (e k) := by
    rw [← Label.value_smul, ← hj']
    rfl
  -- The sum of the labels on the two sheets transforms by `f`.
  have h1 (k : χ.ker) (x : P) : l.value (j ((k : G) • x)) + l.value (j (s • (k : G) • x)) =
      l.value (j x) + l.value (j (s • x)) + signBit (f k) := by
    let k' : χ.ker := ⟨s * k * s, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, hχ, show χ k = 1 from k.2]
      rfl⟩
    have h2 : s • (k : G) • x = (k' : G) • s • x := by
      change _ = (s * k * s) • s • x
      rw [smul_smul, smul_smul, mul_assoc (s * (k : G)), hs, mul_one]
    rw [h2, hl, hl, hf k k' rfl, signBit_mul]
    ring
  have h3 (x : P) : l.value (j (s • x)) + l.value (j (s • s • x)) =
      l.value (j x) + l.value (j (s • x)) + signBit (f s) := by
    rw [smul_smul, hs, one_smul, hfs, add_comm]
    exact (add_zero _).symm
  obtain ⟨b, hb⟩ := exists_descend hq
    (fun x ↦ l.value (j x) + l.value (j (s • x)) - m.value (u x)) fun g x ↦ by
      rw [hu', Label.value_smul]
      rcases Int.units_eq_one_or (χ g) with hg | hg
      · rw [h1 ⟨g, hg⟩ x, add_sub_add_right_eq_sub]
      · have hk : g * s ∈ χ.ker := by
          rw [MonoidHom.mem_ker, map_mul, hg, hχ]
          rfl
        have h4 := h1 ⟨g * s, hk⟩ (s • x)
        have h5 : (g * s) • s • x = g • x := by rw [smul_smul, mul_assoc, hs, mul_one]
        dsimp only at h4
        rw [h5, h3, map_mul, hfs, mul_one] at h4
        rw [h4, show signBit (1 : ℤˣ) = 0 from rfl, add_zero, add_sub_add_right_eq_sub]
  rw [transferRing_cls]
  refine congrArg (cls 1) ?_
  let m' : Label D := ⟨fun y ↦ m.value y + b (d y), fun y ↦ by
    rw [m.flip, hd.map_smul, add_right_comm]⟩
  have hm (x : P) : m'.value (u x) = l.value (j x) + l.value (j (s • x)) := by
    change m.value (u x) + b (d (u x)) = _
    rw [hu, hb, add_sub_cancel]
  rw [← class_eq_w₁ hd m']
  refine transfer_cl hp fun σ ↦ ?_
  obtain ⟨t, rfl⟩ := edge_surj hq σ
  let c : C(P, P) := ⟨(s • ·), continuous_const_smul s⟩
  refine ⟨(singMap i).app _ t, ?_, ?_⟩
  · apply ((TopCat.of B).toSSetObjEquiv _).injective
    ext w : 1
    exact hi _
  have e1 : (singMap q).app _ t = (singMap d).app _ ((singMap u).app _ t) := by
    apply ((TopCat.of B).toSSetObjEquiv _).injective
    ext w : 1
    exact (hu _).symm
  have e2 : (singMap i).app _ t = (singMap r).app _ ((singMap j).app _ t) := by
    apply ((TopCat.of E).toSSetObjEquiv _).injective
    ext w : 1
    exact (hj _).symm
  have e3 : (singMap (deck hp (-1))).app _ ((singMap i).app _ t) =
      (singMap r).app _ ((singMap j).app _ ((singMap c).app _ t)) := by
    apply ((TopCat.of E).toSSetObjEquiv _).injective
    ext w : 1
    refine Eq.trans ?_ (hj _).symm
    refine Eq.trans ?_ (hi' s _).symm
    rw [hχ]
    rfl
  rw [e1, e3, e2, edge_cocycle, edge_cocycle, edge_cocycle, parity_lift, parity_lift, parity_lift]
  simp only [source_map, target_map]
  rw [hm, hm]
  change _ = _ + (l.value (j (s • lst t)) - l.value (j (s • fst t)))
  abel

omit [MulAction ℤˣ E'] in
include hp in
/-- If the class `z ∈ H¹(E; 𝔽₂)` satisfies `z^N = 0` on the total space, for a power `N` of two,
then `(z (z + w₁))^N = 0` on the base, by the norm of the double cover. -/
theorem mul_add_w₁_pow_eq_zero (z : H B 1) {a : ℕ}
    (h : pullRing p (cls 1 z) ^ 2 ^ a = 0) :
    (cls 1 z * (cls 1 z + cls 1 (w₁ hp))) ^ 2 ^ a = 0 := by
  have h1 : pull p R (2 ^ a) (mono z (2 ^ a)) = 0 := by
    refine cls_injective _ ?_
    rw [← pullRing_cls, cls_mono, map_pow, h, map_zero]
  have h2 := cls_norm_pull hp (2 ^ a) (mono z (2 ^ a))
  rw [h1, norm_zero, map_zero] at h2
  have h3 := powerHom_cls (.id B) (cls 1 (w₁ hp)) (mono z (2 ^ a))
  simp only [pullRing_id] at h3
  rw [← h2, cls_mono, map_pow, powerHom_cls_one, pullRing_id] at h3
  exact h3

include hq hp in
/-- **A bound for the height of the class of a character.** In the situation of
`transferRing_w₁_of_character`, let `W → E` be the double cover of the character `e` of the kernel
of `χ`. If the pullback of the class `w₁` of `f` to `W` satisfies `w₁^N = 0`, for a power `N` of
two, then `w₁^{2N} = 0`. -/
theorem pow_w₁_eq_zero_of_character (hs : s * s = 1) (hχ : χ s = -1) (hfs : f s = 1)
    (hf : ∀ k k' : χ.ker, (k' : G) = s * k * s → f k = e k * e k')
    (i : C(P, E)) (hi : ∀ x, p (i x) = q x) (hi' : ∀ (g : G) x, i (g • x) = χ g • i x)
    {W : Type} [TopologicalSpace W] [MulAction ℤˣ W] {r : C(W, E)}
    (hr : IsQuotientCoveringMap r ℤˣ) (j : C(P, W)) (hj : ∀ x, r (j x) = i x)
    (hj' : ∀ (k : χ.ker) x, j (k • x) = e k • j x)
    {D : Type} [TopologicalSpace D] [MulAction ℤˣ D] {d : C(D, B)}
    (hd : IsQuotientCoveringMap d ℤˣ) (u : C(P, D)) (hu : ∀ x, d (u x) = q x)
    (hu' : ∀ (g : G) x, u (g • x) = f g • u x) {a : ℕ}
    (h : pullRing (p.comp r) (cls 1 (w₁ hd)) ^ 2 ^ a = 0) :
    cls 1 (w₁ hd) ^ (2 ^ a * 2) = 0 := by
  have h1 := transferRing_w₁_of_character hq hp hs hχ hfs hf i hi hi' hr j hj hj' hd u hu hu'
  have h2 : transferRing hp (pullRing p (cls 1 (w₁ hd)) + cls 1 (w₁ hr)) = cls 1 (w₁ hd) := by
    rw [map_add, transferRing_pullRing, h1, zero_add]
  have h3 := mul_add_w₁_pow_eq_zero hr (pull p R 1 (w₁ hd)) (a := a) (by
    rw [← pullRing_cls, ← pullRing_comp, h])
  rw [← pullRing_cls, mul_pow] at h3
  have h4 : cls 1 (w₁ hd) ^ 2 ^ a =
      transferRing hp ((pullRing p (cls 1 (w₁ hd)) + cls 1 (w₁ hr)) ^ 2 ^ a) := by
    rw [← transferRing_pow_two_pow, h2]
  rw [pow_mul, pow_two]
  nth_rw 2 [h4]
  rw [← transferRing_pullRing_mul, map_pow, h3, map_zero]

end Height.DoubleCover

end TopComb
