module

public import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation
public import TopComb.TransformationGroups.DoldFamily
public import TopComb.TransformationGroups.UniversalTwistedEquivalence

/-!
# Lifting maps up to homotopy relative to a cofibration

Let `p : Y → Z` be a `G`-map and `h : X → Z` a `G`-map, let `A ⊆ X` be a `G`-cofibration, and let
a `G`-map `f_A : A → Y` and a `G`-homotopy `H_A : h | A ≃ p f_A` be given. The points of the mapping
path space of `p` over `z` are the pairs `(y, ω)` of a point `y` and a path `ω` from `p y` to `z`.
So `(f_A, H_A)` is a lift of `h | A` to the mapping path space, and an extension `(f, H)` to `X` is
a lift of `h`.

* `TopComb.LiftContraction`: fibrewise contractions of the mapping path space, parametrized by a
  `G`-space `E` and equivariant for the diagonal action.
* `TopComb.LiftContraction.exists_extension`: if there is such a contraction for `E = X ∖ A`, then
  extensions `(f, H)` exist.
* `TopComb.nonempty_liftContraction_of_numerable`: a contraction exists if `p` is an ordinary
  homotopy equivalence and `E` is a numerable free `G`-space.

This is T. tom Dieck, *Transformation Groups*, II(2.11), Exercise 4.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

section Contraction

variable {G : Type*} [Group G] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Y] [ContinuousConstSMul G Z]

/-- The action of `g` on the mapping path space of a `G`-map `p`: `g (y, ω) = (g y, g ω)`. -/
def smulPath (p : C(Y, Z)) (hp : ∀ (g : G) y, p (g • y) = g • p y) (g : G)
    (m : MappingPathSpace p) : MappingPathSpace p :=
  ⟨(g • m.val.1, ⟨fun u ↦ g • m.val.2 u, (map_continuous m.val.2).const_smul g⟩),
    (congrArg (g • ·) m.property).trans (hp g m.val.1).symm⟩

/-- **Contractions of the mapping path space.** For a `G`-map `p : Y → Z` and a `G`-space `E`, a
family of fibrewise contractions of the mapping path space of `p` over `Z`, parametrized by `E` and
equivariant for the diagonal action. The contraction for `e ∈ E` starts at the identity, preserves
the endpoint of the paths, and its last map depends on the endpoint only. The section `s` of the
endpoint map need not be equivariant. -/
structure LiftContraction (p : C(Y, Z)) (hp : ∀ (g : G) y, p (g • y) = g • p y) (E : Type*)
    [TopologicalSpace E] [MulAction G E] where
  /-- The contraction. -/
  toFun : C(I × E × MappingPathSpace p, MappingPathSpace p)
  /-- A section of the endpoint map. -/
  section' : C(Z, MappingPathSpace p)
  endpoint_section : ∀ z, (section' z).val.2 1 = z
  map_smul : ∀ (g : G) t e m,
    toFun (t, g • e, smulPath p hp g m) = smulPath p hp g (toFun (t, e, m))
  map_zero : ∀ e m, toFun (0, e, m) = m
  map_one : ∀ e m m', m.val.2 1 = m'.val.2 1 → toFun (1, e, m) = toFun (1, e, m')
  endpoint : ∀ t e m, (toFun (t, e, m)).val.2 1 = m.val.2 1

end Contraction

/-- **Ordinary homotopy equivalences over numerable free `G`-spaces.** If the `G`-map `p : Y → Z` is
an ordinary homotopy equivalence and `E` is a numerable free `G`-space, then the mapping path space
of `p` has a contraction parametrized by `E`. -/
theorem nonempty_liftContraction_of_numerable {G E Y Z : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] [MulAction G E] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] [ContinuousSMul G Y] [ContinuousSMul G Z]
    (hE : MilnorJoin.IsNumerablePrincipal G E) (p : ContinuousMap.HomotopyEquiv Y Z)
    (hp : ∀ (g : G) y, p.toFun (g • y) = g • p.toFun y) :
    Nonempty (LiftContraction p.toFun hp E) := by
  let P := MappingPathSpace p.toFun
  let : MulAction G P := {
    smul := smulPath p.toFun hp
    one_smul m := Subtype.ext (Prod.ext (one_smul G _)
      (ContinuousMap.ext fun u ↦ one_smul G (m.val.2 u)))
    mul_smul g h m := Subtype.ext (Prod.ext (mul_smul g h _)
      (ContinuousMap.ext fun u ↦ mul_smul g h (m.val.2 u))) }
  have : ContinuousSMul G P := ⟨by
    refine ((continuous_fst.smul continuous_snd.subtype_val.fst).prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.fst.smul (continuous_fst.snd.subtype_val.snd.eval continuous_snd)⟩
  obtain ⟨⟨s, hs⟩, C, h0, h1, hfix⟩ := Dold.mappingPathContraction p
  obtain ⟨π, hi, hsec⟩ := MilnorJoin.isNumerablePrincipal_iff.1 hE
  let q : P → Z := fun m ↦ m.val.2 1
  obtain ⟨T, he, ht0, ht1, hq⟩ := Dold.contract π hi hsec q (fun _ _ ↦ rfl) C h0 h1 hfix
  exact ⟨⟨T, s, hs, he, ht0, ht1, hq⟩⟩

section Extension

universe u w

variable {G : Type w} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A : Set X} {Y Z : Type*} [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]

/-- The complement `X ∖ A` of an invariant subset as an invariant subset. -/
def complementSub (A : Set X) (hA : ∀ (g : G), ∀ a ∈ A, g • a ∈ A) : SubMulAction G X where
  carrier := Aᶜ
  smul_mem' g x hx h := hx (by simpa using hA g⁻¹ _ h)

/-- The time `t ↦ (t - r) / (1 - r)` cut off to the unit interval. -/
private def rest (t r : I) : I := projIcc 0 1 zero_le_one (((t : ℝ) - r) / (1 - r))

private theorem rest_self (r : I) : rest r r = 0 := by
  rw [rest, sub_self, zero_div]
  exact projIcc_left _

private theorem rest_zero (t : I) : rest t 0 = t := by
  rw [rest]
  simp

private theorem rest_one {r : I} (hr : r < 1) : rest 1 r = 1 := by
  have h : (1 : ℝ) - r ≠ 0 := (sub_pos.2 (Subtype.coe_lt_coe.2 hr)).ne'
  rw [rest, Icc.coe_one, div_self h]
  exact projIcc_right _

private theorem continuous_rest {T : Type*} [TopologicalSpace T] {t r : T → I} (ht : Continuous t)
    (hr : Continuous r) (h : ∀ x, r x < 1) : Continuous fun x ↦ rest (t x) (r x) :=
  continuous_projIcc.comp (((continuous_subtype_val.comp ht).sub
    (continuous_subtype_val.comp hr)).div (continuous_const.sub (continuous_subtype_val.comp hr))
      fun x ↦ (sub_pos.2 (Subtype.coe_lt_coe.2 (h x))).ne')

/-- The time `r ↦ 3 r - 1` cut off to the unit interval. -/
private def ramp (r : I) : I := projIcc 0 1 zero_le_one (3 * (r : ℝ) - 1)

private theorem continuous_ramp : Continuous ramp := continuous_projIcc.comp (by fun_prop)

private theorem ramp_eq_zero {r : I} (h : (r : ℝ) < 1 / 3) : ramp r = 0 :=
  projIcc_of_le_left _ (by linarith)

private theorem ramp_eq_one {r : I} (h : 2 / 3 < (r : ℝ)) : ramp r = 1 :=
  projIcc_of_right_le _ (by linarith)

/-- Near `A`, the pair `(f_A, H_A)` extends to a lift: follow `h` along the deformation until it
reaches `A`, then follow `H_A`. -/
private theorem exists_near (hcof : IsGCofibration G A) {p : C(Y, Z)}
    (hp : ∀ (g : G) y, p (g • y) = g • p y) [ContinuousConstSMul G Z]
    (h : C(X, Z)) (hG : ∀ (g : G) x, h (g • x) = g • h x) (fA : X → Y) (hfc : ContinuousOn fA A)
    (hfG : ∀ (g : G), ∀ a ∈ A, fA (g • a) = g • fA a) (HA : I × X → Z)
    (hHc : ContinuousOn HA (univ ×ˢ A))
    (hHG : ∀ (g : G) t, ∀ a ∈ A, HA (t, g • a) = g • HA (t, a)) (hH0 : ∀ a ∈ A, HA (0, a) = h a)
    (hH1 : ∀ a ∈ A, HA (1, a) = p (fA a)) :
    ∃ (φ : C(X, I)) (S : C({x : X // φ x < 1}, MappingPathSpace p)),
      (∀ (g : G) x, φ (g • x) = φ x) ∧ (∀ x, φ x = 0 ↔ x ∈ A) ∧
      (∀ (g : G) x (hx : φ (g • x.val) < 1), S ⟨g • x.val, hx⟩ = smulPath p hp g (S x)) ∧
      (∀ x, (S x).val.2 1 = h x) ∧
      ∀ x, x.val ∈ A → (S x).val.1 = fA x ∧ ∀ t, (S x).val.2 (σ t) = HA (t, x) := by
  classical
  obtain ⟨H, φ, hHg, hφg, h0, hfix, hφ, hreach⟩ := hcof.exists_invariant_deformation
  let V := {x : X // φ x < 1}
  have hend (x : V) : H (1, x.val) ∈ A := hreach 1 x (le_one') x.2
  let K : I × V → Z := fun z ↦ if z.1 ≤ φ z.2.val then h (H (z.1, z.2.val)) else
    HA (rest z.1 (φ z.2.val), H (z.1, z.2.val))
  have hv : Continuous fun z : I × V ↦ z.2.val := continuous_subtype_val.comp continuous_snd
  have hφv : Continuous fun z : I × V ↦ φ z.2.val := φ.continuous.comp hv
  have hHv : Continuous fun z : I × V ↦ H (z.1, z.2.val) :=
    H.continuous.comp (continuous_fst.prodMk hv)
  have hKc : Continuous K := by
    refine continuous_if_le continuous_fst hφv (h.continuous.comp hHv).continuousOn ?_ ?_
    · refine hHc.comp (Continuous.continuousOn ?_) fun z hz ↦ ⟨trivial, hreach _ _ hz z.2.property⟩
      exact (continuous_rest continuous_fst hφv fun z ↦ z.2.property).prodMk hHv
    · rintro z hz
      rw [hz, rest_self, hH0 _ (hreach _ _ le_rfl z.2.property)]
  have hK0 (x : V) : K (0, x) = h x := by
    change (if (0 : I) ≤ φ x.val then _ else _) = _
    rw [ite_eq_left nonneg', h0]
  have hK1 (x : V) : K (1, x) = p (fA (H (1, x.val))) := by
    change (if (1 : I) ≤ φ x.val then _ else _) = _
    rw [ite_eq_right (not_le.2 x.2), rest_one x.2, hH1 _ (hend x)]
  let S₀ : V → MappingPathSpace p := fun x ↦
    ⟨(fA (H (1, x.val)), ⟨fun u ↦ K (σ u, x),
      hKc.comp (continuous_symm.prodMk continuous_const)⟩), by
      change K (σ 0, x) = _
      rw [symm_zero, hK1]⟩
  have hS₀ : Continuous S₀ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuousOn_univ.1 (hfc.comp (hHv.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun x _ ↦ hend x)
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact hKc.comp ((continuous_symm.comp continuous_snd).prodMk continuous_fst)
  have hKG (g : G) (t : I) (x : V) (hx : φ (g • x.val) < 1) :
      K (t, ⟨g • x.val, hx⟩) = g • K (t, x) := by
    change (if t ≤ φ (g • x.val) then h (H (t, g • x.val)) else
      HA (rest t (φ (g • x.val)), H (t, g • x.val))) =
        g • (if t ≤ φ x.val then h (H (t, x.val)) else HA (rest t (φ x.val), H (t, x.val)))
    rw [hφg, hHg]
    split_ifs with ht
    · exact hG g _
    · exact hHG g _ _ (hreach _ _ (not_le.1 ht).le x.2)
  refine ⟨φ, ⟨S₀, hS₀⟩, hφg, hφ, fun g x hx ↦ Subtype.ext (Prod.ext ?_
    (ContinuousMap.ext fun u ↦ hKG g (σ u) x hx)), fun x ↦ ?_, fun x hx ↦ ⟨?_, fun t ↦ ?_⟩⟩
  · change fA (H (1, g • x.val)) = g • fA (H (1, x.val))
    rw [hHg, hfG _ _ (hend x)]
  · change K (σ 1, x) = _
    rw [symm_one, hK0]
  · change fA (H (1, x.val)) = _
    rw [hfix 1 _ hx]
  · change K (σ (σ t), x) = _
    rw [symm_symm]
    change (if t ≤ φ x.val then h (H (t, x.val)) else HA (rest t (φ x.val), H (t, x.val))) = _
    rw [(hφ _).2 hx, rest_zero, hfix t _ hx]
    split_ifs with ht
    · rw [le_antisymm ht nonneg', hH0 _ hx]
    · rfl

namespace LiftContraction

variable [ContinuousConstSMul G Z] {p : C(Y, Z)}
  {hp : ∀ (g : G) y, p (g • y) = g • p y}

/-- **Relative lifting up to homotopy** (T. tom Dieck, *Transformation Groups*, II(2.11),
Exercise 4). Let `A ⊆ X` be a `G`-cofibration and let the mapping path space of the `G`-map
`p : Y → Z` have a contraction parametrized by `X ∖ A`. Given a `G`-map `h : X → Z`, a `G`-map
`f_A : A → Y` and a `G`-homotopy `H_A : h | A ≃ p f_A`, there are a `G`-map `f : X → Y` extending
`f_A` and a `G`-homotopy `H : h ≃ p f` extending `H_A`. -/
theorem exists_extension (hcof : IsGCofibration G A)
    (c : LiftContraction p hp (complementSub A hcof.2.1)) (h : C(X, Z))
    (hG : ∀ (g : G) x, h (g • x) = g • h x) (fA : X → Y) (hfc : ContinuousOn fA A)
    (hfG : ∀ (g : G), ∀ a ∈ A, fA (g • a) = g • fA a) (HA : I × X → Z)
    (hHc : ContinuousOn HA (univ ×ˢ A))
    (hHG : ∀ (g : G) t, ∀ a ∈ A, HA (t, g • a) = g • HA (t, a)) (hH0 : ∀ a ∈ A, HA (0, a) = h a)
    (hH1 : ∀ a ∈ A, HA (1, a) = p (fA a)) :
    ∃ (f : C(X, Y)) (H : C(I × X, Z)), (∀ (g : G) x, f (g • x) = g • f x) ∧
      (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ (∀ x, H (0, x) = h x) ∧
      (∀ x, H (1, x) = p (f x)) ∧ (∀ a ∈ A, f a = fA a) ∧ ∀ t, ∀ a ∈ A, H (t, a) = HA (t, a) := by
  classical
  obtain ⟨φ, S, hφg, hφ, hSG, hS1, hSA⟩ :=
    exists_near hcof hp h hG fA hfc hfG HA hHc hHG hH0 hH1
  let E := complementSub A hcof.2.1
  have h01 {x : X} (hx : x ∈ A) : φ x < 1 := by rw [(hφ x).2 hx]; exact zero_lt_one
  -- the lift: `S` near `A`, then contracted, and the section away from `A`
  let F : X → MappingPathSpace p := fun x ↦
    if hx : x ∈ A then S ⟨x, h01 hx⟩ else
      if h1 : φ x < 1 then c.toFun (ramp (φ x), ⟨x, hx⟩, S ⟨x, h1⟩)
      else c.toFun (1, ⟨x, hx⟩, c.section' (h x))
  have hF1 (x : X) (hx : (φ x : ℝ) < 1 / 3) (h1 : φ x < 1) : F x = S ⟨x, h1⟩ := by
    by_cases hA : x ∈ A
    · exact dite_eq_left hA
    · refine (dite_eq_right hA).trans ((dite_eq_left h1).trans ?_)
      rw [ramp_eq_zero hx, c.map_zero]
  have hF2 (x : X) (hA : x ∉ A) (h1 : φ x < 1) :
      F x = c.toFun (ramp (φ x), ⟨x, hA⟩, S ⟨x, h1⟩) :=
    (dite_eq_right hA).trans (dite_eq_left h1)
  have hF3 (x : X) (hA : x ∉ A) (hx : 2 / 3 < (φ x : ℝ)) :
      F x = c.toFun (1, ⟨x, hA⟩, c.section' (h x)) := by
    by_cases h1 : φ x < 1
    · rw [hF2 x hA h1, ramp_eq_one hx]
      exact c.map_one _ _ _ ((hS1 _).trans (c.endpoint_section _).symm)
    · exact (dite_eq_right hA).trans (dite_eq_right h1)
  have hcφ : Continuous fun x ↦ (φ x : ℝ) := continuous_subtype_val.comp φ.continuous
  have hlift {W : Set X} (hW : IsOpen W) (hc : Continuous fun x : W ↦ F x) {x : X} (hx : x ∈ W) :
      ContinuousAt F x :=
    (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (hW.mem_nhds hx)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : (φ x : ℝ) < 1 / 3
    · have h1 (y : {y | (φ y : ℝ) < 1 / 3}) : φ y < 1 :=
        Subtype.coe_lt_coe.1 (lt_trans y.2 (by norm_num : (1 / 3 : ℝ) < 1))
      refine hlift (isOpen_lt hcφ continuous_const) ?_ hx
      rw [show (fun y : {y | (φ y : ℝ) < 1 / 3} ↦ F y) =
        fun y : {y | (φ y : ℝ) < 1 / 3} ↦ S ⟨y, h1 y⟩ from funext fun y ↦ hF1 y y.2 (h1 y)]
      exact S.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hA' (y : X) (hy : 0 < (φ y : ℝ)) : y ∉ A := fun h2 ↦ by
      rw [(hφ y).2 h2] at hy
      exact lt_irrefl _ hy
    by_cases hx' : (φ x : ℝ) < 1
    · let W := {y | 0 < (φ y : ℝ)} ∩ {y | (φ y : ℝ) < 1}
      refine hlift (W := W) ((isOpen_lt continuous_const hcφ).inter
        (isOpen_lt hcφ continuous_const)) ?_ ⟨show (0 : ℝ) < φ x by linarith [not_lt.1 hx], hx'⟩
      rw [show (fun y : W ↦ F y) = fun y : W ↦ c.toFun (ramp (φ y), ⟨y, hA' y y.2.1⟩,
        S ⟨y, Subtype.coe_lt_coe.1 y.2.2⟩) from funext fun y ↦ hF2 y _ _]
      exact c.toFun.continuous.comp ((continuous_ramp.comp (by fun_prop)).prodMk
        ((continuous_subtype_val.subtype_mk _).prodMk
          (S.continuous.comp (continuous_subtype_val.subtype_mk _))))
    · let W := {y | 2 / 3 < (φ y : ℝ)}
      refine hlift (W := W) (isOpen_lt continuous_const hcφ) ?_
        (lt_of_lt_of_le (by norm_num) (not_lt.1 hx'))
      rw [show (fun y : W ↦ F y) = fun y : W ↦
        c.toFun (1, ⟨y, hA' y (lt_trans (by norm_num) y.2)⟩, c.section' (h y)) from
        funext fun y ↦ hF3 y _ y.2]
      exact c.toFun.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.subtype_mk _).prodMk
          (c.section'.continuous.comp (h.continuous.comp continuous_subtype_val))))
  have hFG (g : G) (x : X) : F (g • x) = smulPath p hp g (F x) := by
    by_cases hA : x ∈ A
    · have hA' := hcof.2.1 g x hA
      rw [show F x = _ from dite_eq_left hA, show F (g • x) = _ from dite_eq_left hA']
      exact hSG g ⟨x, _⟩ _
    have hA' : g • x ∉ A := (complementSub A hcof.2.1).smul_mem g hA
    by_cases h1 : φ x < 1
    · have h1' : φ (g • x) < 1 := by rwa [hφg]
      rw [hF2 _ hA h1, hF2 _ hA' h1', ← c.map_smul, hφg, ← hSG g ⟨x, h1⟩ h1']
      rfl
    · have h1' : ¬ φ (g • x) < 1 := by rwa [hφg]
      rw [show F x = _ from (dite_eq_right hA).trans (dite_eq_right h1),
        show F (g • x) = _ from (dite_eq_right hA').trans (dite_eq_right h1'), ← c.map_smul]
      refine c.map_one _ _ _ ((c.endpoint_section _).trans ((hG g x).trans ?_))
      exact congrArg (g • ·) (c.endpoint_section _).symm
  have hFe (x : X) : (F x).val.2 1 = h x := by
    by_cases hA : x ∈ A
    · rw [show F x = _ from dite_eq_left hA, hS1]
    by_cases h1 : φ x < 1
    · rw [hF2 _ hA h1, c.endpoint, hS1]
    · rw [show F x = _ from (dite_eq_right hA).trans (dite_eq_right h1), c.endpoint,
        c.endpoint_section]
  have hFA (x : X) (hA : x ∈ A) : F x = S ⟨x, h01 hA⟩ := dite_eq_left hA
  refine ⟨⟨fun x ↦ (F x).val.1, hFc.subtype_val.fst⟩, ⟨fun z ↦ (F z.2).val.2 (σ z.1),
    (hFc.comp continuous_snd).subtype_val.snd.eval (continuous_symm.comp continuous_fst)⟩,
    fun g x ↦ congrArg (fun m : MappingPathSpace p ↦ m.val.1) (hFG g x),
    fun g t x ↦ congrArg (fun m : MappingPathSpace p ↦ m.val.2 (σ t)) (hFG g x), fun x ↦ ?_,
    fun x ↦ ?_, fun a ha ↦ ?_, fun t a ha ↦ ?_⟩
  · change (F x).val.2 (σ 0) = _
    rw [symm_zero, hFe]
  · change (F x).val.2 (σ 1) = _
    rw [symm_one]
    exact (F x).property
  · change (F a).val.1 = _
    rw [hFA a ha]
    exact (hSA _ ha).1
  · change (F a).val.2 (σ t) = _
    rw [hFA a ha]
    exact (hSA _ ha).2 t

end LiftContraction

end Extension

end TopComb
