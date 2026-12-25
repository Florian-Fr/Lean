module

public import TopComb.ChernClasses.Classes

/-!
# The Thom pair of a complex vector bundle and the projective completion

Let `E` be a complex vector bundle over an arbitrary space `X`, given as a family of projections of
`V`, and `E ⊕ ℂ` its sum with the trivial line bundle.

* `ComplexProjectionBundle.Tot`: the total space, and `ComplexProjectionBundle.thomPair`: the pair
  `(E, E − 0)`;
* `ComplexProjectionBundle.affine`: the open embedding `E → P(E ⊕ ℂ)`, `v ↦ [v : 1]`;
* `ComplexProjectionBundle.apexCompl`: the open set `U ⊆ P(E ⊕ ℂ)` of the points `[v : t]` with
  `v ≠ 0`, and `ComplexProjectionBundle.completionPair`: the pair `(P(E ⊕ ℂ), U)`;
* `ComplexProjectionBundle.isIso_affinePairMap`: **excision**: the embedding induces an isomorphism
  `H*(P(E ⊕ ℂ), U) ≅ H*(E, E − 0)`;
* `ComplexProjectionBundle.injective_infinityMap`: the restriction `H*(U) → H*(P(E))` to the
  points `[v : 0]` is injective.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti
open scoped ComplexInnerProductSpace

namespace TopComb

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (E : ComplexProjectionBundle X V)

/-! ### Lines spanned by vectors -/

variable {E}

/-- The line spanned by a nonzero vector of a fibre. -/
def lineOf (x : X) (w : V) (hw : w ∈ E.fiber x) (h0 : w ≠ 0) : E.Projective :=
  E.line (.of x (unitVector w) ((E.fiber x).smul_mem _ hw) (norm_unitVec h0))

@[simp] theorem toBase_lineOf (x : X) (w : V) (hw : w ∈ E.fiber x) (h0 : w ≠ 0) :
    E.toBase (lineOf x w hw h0) = x := E.toBase_line _

theorem line_eq_lineOf (z : E.Sph) : E.line z = lineOf z.pt z.vec z.vec_mem z.vec_ne_zero :=
  congrArg E.line (Sph.ext rfl (unitVec_of_norm_eq_one z.norm_vec).symm)

/-- Multiples of a vector span the same line. -/
theorem lineOf_smul {x x' : X} {w w' : V} (hw : w ∈ E.fiber x) (h0 : w ≠ 0) (hw' : w' ∈ E.fiber x')
    (h0' : w' ≠ 0) (hx : x = x') {c : ℂ} (hc : c ≠ 0) (h : w = c • w') :
    lineOf x w hw h0 = lineOf x' w' hw' h0' := by
  subst hx
  have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  let g : Circle := ⟨(‖c‖ : ℂ)⁻¹ * c, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)])⟩
  have hg : w = ((‖c‖ : ℝ) : ℂ) • (g : ℂ) • w' := by
    change w = (‖c‖ : ℂ) • ((‖c‖ : ℂ)⁻¹ * c) • w'
    rw [smul_smul, mul_inv_cancel_left₀ hn, h]
  have h₂ : unitVector w = (g : ℂ) • unitVector w' := by
    rw [hg, unitVec_smul_of_pos (norm_pos_iff.2 hc), unitVec_circle_smul]
  have h₁ : (Sph.of x (unitVector w) ((E.fiber x).smul_mem _ hw) (norm_unitVec h0) : E.Sph) =
      g • Sph.of x (unitVector w') ((E.fiber x).smul_mem _ hw') (norm_unitVec h0') :=
    Sph.ext rfl h₂
  exact (congrArg E.line h₁).trans (E.isOrbitMap_line.map_smul g _)

theorem lineOf_eq_line_iff {x : X} {w : V} (hw : w ∈ E.fiber x) (h0 : w ≠ 0) {z : E.Sph} :
    lineOf x w hw h0 = E.line z ↔ z.pt = x ∧ ∃ c : ℂ, c ≠ 0 ∧ w = c • z.vec := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (E.isOrbitMap_line.eq_iff _ _).1 h
    refine ⟨congrArg Sph.pt hg, (‖w‖ : ℂ) * g, mul_ne_zero
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) (Circle.coe_ne_zero g), ?_⟩
    have h' : (g : ℂ) • z.vec = unitVector w := congrArg Sph.vec hg
    rw [mul_smul, h', unitVector, smul_smul, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)), one_smul]
  · rintro ⟨rfl, c, hc, h⟩
    rw [line_eq_lineOf]
    exact lineOf_smul _ _ _ _ rfl hc h

/-- Continuity of a family of lines. -/
theorem continuous_lineOf {A : Type*} [TopologicalSpace A] {f : A → X} {w : A → V}
    (hf : Continuous f) (hw : Continuous w) (h : ∀ a, w a ∈ E.fiber (f a)) (h0 : ∀ a, w a ≠ 0) :
    Continuous fun a ↦ lineOf (f a) (w a) (h a) (h0 a) :=
  E.line.continuous.comp (Sph.continuous_iff.2 ⟨hf, continuous_unitVec hw h0⟩)

theorem FiberMap.projMap_lineOf {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E')
    (x : X) (w : V) (hw : w ∈ E.fiber x) (h0 : w ≠ 0) : φ.projMap (lineOf x w hw h0) =
      lineOf (g x) (φ.op x w) (φ.mem x w hw) fun h ↦ h0 (φ.inj x w hw h) :=
  (φ.projMap_line _).trans (congrArg E'.line (Sph.ext rfl (unitVec_map_unitVec (φ.op x) h0)))

variable (E)

/-! ### The total space and the Thom pair -/

/-- The total space of the bundle. -/
def Tot : Type := {z : X × V // E.pr z.1 z.2 = z.2}

instance : TopologicalSpace E.Tot := inferInstanceAs (TopologicalSpace {_z : X × V // _})

namespace Tot

variable {E}

/-- The base point of a vector. -/
def pt (z : E.Tot) : X := z.1.1

/-- The underlying vector. -/
def vec (z : E.Tot) : V := z.1.2

/-- A vector of the fibre over `x`, as a point of the total space. -/
def of (x : X) (v : V) (hv : v ∈ E.fiber x) : E.Tot := ⟨(x, v), E.mem_fiber.1 hv⟩

@[simp] theorem pt_of (x : X) (v : V) (hv : v ∈ E.fiber x) : (of x v hv).pt = x := rfl

@[simp] theorem vec_of (x : X) (v : V) (hv : v ∈ E.fiber x) : (of x v hv).vec = v := rfl

theorem vec_mem (z : E.Tot) : z.vec ∈ E.fiber z.pt := E.mem_fiber.2 z.2

theorem ext {z z' : E.Tot} (h : z.pt = z'.pt) (h' : z.vec = z'.vec) : z = z' :=
  Subtype.ext (Prod.ext h h')

@[fun_prop] theorem continuous_pt : Continuous (pt : E.Tot → X) :=
  continuous_fst.comp continuous_subtype_val

@[fun_prop] theorem continuous_vec : Continuous (vec : E.Tot → V) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_iff {A : Type*} [TopologicalSpace A] {f : A → E.Tot} :
    Continuous f ↔ Continuous (fun a ↦ (f a).pt) ∧ Continuous fun a ↦ (f a).vec :=
  ⟨fun h ↦ ⟨continuous_pt.comp h, continuous_vec.comp h⟩,
    fun h ↦ Continuous.subtype_mk (h.1.prodMk h.2) _⟩

end Tot

/-- The projection of the total space onto the base. -/
def totBase : C(E.Tot, X) := ⟨Tot.pt, Tot.continuous_pt⟩

/-- The zero section. -/
def zeroSection : C(X, E.Tot) :=
  ⟨fun x ↦ .of x 0 (E.fiber x).zero_mem, Tot.continuous_iff.2 ⟨continuous_id, continuous_const⟩⟩

/-- **The Thom pair** `(E, E − 0)`. -/
abbrev thomPair : TopPair := TopPair.ofSubset (X := TopCat.of E.Tot) {z | z.vec ≠ 0}

/-! ### The projective completion -/

/-- The sum `E ⊕ ℂ` with the trivial line bundle. -/
abbrev plus : ComplexProjectionBundle X (WithLp 2 (V × ℂ)) := E.sum (trivial X ℂ)

variable {E} in
theorem mem_plus {x : X} {v : V} (hv : v ∈ E.fiber x) (t : ℂ) :
    WithLp.toLp 2 (v, t) ∈ E.plus.fiber x :=
  E.mem_fiber_sum.2 ⟨hv, (mem_fiber _).2 rfl⟩

omit [InnerProductSpace ℂ V] in
theorem toLp_ne_zero_of_left {v : V} (hv : v ≠ 0) (t : ℂ) : WithLp.toLp 2 (v, t) ≠ 0 :=
  fun h ↦ hv (congrArg WithLp.fst h)

omit [InnerProductSpace ℂ V] in
theorem toLp_ne_zero_of_right (v : V) {t : ℂ} (ht : t ≠ 0) : WithLp.toLp 2 (v, t) ≠ 0 :=
  fun h ↦ ht (congrArg WithLp.snd h)

/-- The point `[v : t]` of `P(E ⊕ ℂ)` for `v ≠ 0`. -/
abbrev homLeft (x : X) (v : V) (hv : v ∈ E.fiber x) (h0 : v ≠ 0) (t : ℂ) : E.plus.Projective :=
  lineOf x (WithLp.toLp 2 (v, t)) (mem_plus hv t) (toLp_ne_zero_of_left h0 t)

/-- The point `[v : t]` of `P(E ⊕ ℂ)` for `t ≠ 0`. -/
abbrev homRight (x : X) (v : V) (hv : v ∈ E.fiber x) (t : ℂ) (h0 : t ≠ 0) : E.plus.Projective :=
  lineOf x (WithLp.toLp 2 (v, t)) (mem_plus hv t) (toLp_ne_zero_of_right v h0)

/-- **The affine part** `E → P(E ⊕ ℂ)`, `v ↦ [v : 1]`. -/
def affine : C(E.Tot, E.plus.Projective) :=
  ⟨fun z ↦ E.homRight z.pt z.vec z.vec_mem 1 one_ne_zero,
    continuous_lineOf Tot.continuous_pt ((WithLp.prod_continuous_toLp 2 V ℂ).comp
      (Tot.continuous_vec.prodMk continuous_const)) _ _⟩

/-- The inclusion `E → E ⊕ ℂ`, `v ↦ (v, 0)`. -/
def inlMap : FiberMap (.id X) E E.plus where
  op := .const X ((WithLp.prodContinuousLinearEquiv 2 ℂ V ℂ).symm.toContinuousLinearMap.comp
    (.inl ℂ V ℂ))
  mem _ _ hv := mem_plus hv 0
  inj _ _ _ h := congrArg WithLp.fst h

/-- The points `[v : t]` with `v ≠ 0`, the complement of the section `[0 : 1]`. -/
def apexCompl : Set E.plus.Projective := E.plus.line '' {z | z.vec.fst ≠ 0}

/-- The points `[v : t]` with `t ≠ 0`. -/
def affinePart : Set E.plus.Projective := E.plus.line '' {z | z.vec.snd ≠ 0}

theorem continuous_fst_vec : Continuous fun z : E.plus.Sph ↦ z.vec.fst :=
  (WithLp.prod_continuous_ofLp 2 V ℂ).fst.comp Sph.continuous_vec

theorem continuous_snd_vec : Continuous fun z : E.plus.Sph ↦ z.vec.snd :=
  (WithLp.prod_continuous_ofLp 2 V ℂ).snd.comp Sph.continuous_vec

theorem isOpen_apexCompl : IsOpen E.apexCompl :=
  E.plus.isOrbitMap_line.isOpenQuotientMap.isOpenMap _
    (isOpen_ne_fun E.continuous_fst_vec continuous_const)

theorem isOpen_affinePart : IsOpen E.affinePart :=
  E.plus.isOrbitMap_line.isOpenQuotientMap.isOpenMap _
    (isOpen_ne_fun E.continuous_snd_vec continuous_const)

variable {E}

theorem line_mem_apexCompl {z : E.plus.Sph} : E.plus.line z ∈ E.apexCompl ↔ z.vec.fst ≠ 0 := by
  refine ⟨fun ⟨z', h', h⟩ ↦ ?_, fun h ↦ ⟨z, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := (E.plus.isOrbitMap_line.eq_iff _ _).1 h
  exact fun h0 ↦ h' (show (g : ℂ) • z.vec.fst = 0 by rw [h0, smul_zero])

theorem line_mem_affinePart {z : E.plus.Sph} : E.plus.line z ∈ E.affinePart ↔ z.vec.snd ≠ 0 := by
  refine ⟨fun ⟨z', h', h⟩ ↦ ?_, fun h ↦ ⟨z, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := (E.plus.isOrbitMap_line.eq_iff _ _).1 h
  exact fun h0 ↦ h' (show (g : ℂ) • z.vec.snd = 0 by rw [h0, smul_zero])

theorem lineOf_mem_apexCompl {x : X} {w : WithLp 2 (V × ℂ)} (hw : w ∈ E.plus.fiber x)
    (h0 : w ≠ 0) : lineOf x w hw h0 ∈ E.apexCompl ↔ w.fst ≠ 0 := by
  refine line_mem_apexCompl.trans (not_congr ?_)
  change (‖w‖ : ℂ)⁻¹ • w.fst = 0 ↔ _
  rw [smul_eq_zero_iff_right (inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)))]

variable (E)

theorem apexCompl_union_affinePart : E.apexCompl ∪ E.affinePart = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨z, rfl⟩ := E.plus.isOrbitMap_line.surjective y
  rw [mem_union, line_mem_apexCompl, line_mem_affinePart]
  by_contra! h
  exact z.vec_ne_zero (WithLp.ofLp_injective 2 (Prod.ext h.1 h.2))

/-! ### The affine part is an open embedding -/

/-- The unit vectors over the affine part. -/
abbrev AffineSph : Set E.plus.Sph := E.plus.line ⁻¹' E.affinePart

/-- The projection of the unit vectors onto the affine part. -/
def affineLine : C(E.AffineSph, E.affinePart) :=
  ⟨E.affinePart.restrictPreimage E.plus.line, E.plus.line.continuous.restrictPreimage⟩

theorem isQuotientMap_affineLine : IsQuotientMap E.affineLine :=
  (JoinBorel.isOpenQuotientMap_restrictPreimage
    E.plus.isOrbitMap_line.isOpenQuotientMap E.affinePart).isQuotientMap

/-- The map `(v, t) ↦ v / t` on the unit vectors. -/
def affineSphInv : C(E.AffineSph, E.Tot) :=
  ⟨fun z ↦ .of z.1.pt (z.1.vec.snd⁻¹ • z.1.vec.fst)
    ((E.fiber _).smul_mem _ (E.mem_fiber_sum.1 z.1.vec_mem).1),
    Tot.continuous_iff.2 ⟨Sph.continuous_pt.comp continuous_subtype_val,
      ((E.continuous_snd_vec.comp continuous_subtype_val).inv₀ fun z ↦
        line_mem_affinePart.1 z.2).smul (E.continuous_fst_vec.comp continuous_subtype_val)⟩⟩

theorem factorsThrough_affineSphInv : Function.FactorsThrough E.affineSphInv E.affineLine := by
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
  obtain ⟨g, rfl⟩ := (E.plus.isOrbitMap_line.eq_iff z z').1 (congrArg Subtype.val h)
  refine Tot.ext rfl ?_
  change ((g : ℂ) • z'.vec.snd)⁻¹ • ((g : ℂ) • z'.vec.fst) = z'.vec.snd⁻¹ • z'.vec.fst
  rw [smul_eq_mul, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ (Circle.coe_ne_zero g),
    one_mul]

/-- The map `[v : t] ↦ v / t`. -/
def affineInv : C(E.affinePart, E.Tot) :=
  E.isQuotientMap_affineLine.lift E.affineSphInv E.factorsThrough_affineSphInv

theorem affineInv_line (z : E.plus.Sph) (hz : E.plus.line z ∈ E.affinePart) :
    E.affineInv ⟨E.plus.line z, hz⟩ = .of z.pt (z.vec.snd⁻¹ • z.vec.fst)
      ((E.fiber _).smul_mem _ (E.mem_fiber_sum.1 z.vec_mem).1) :=
  DFunLike.congr_fun (E.isQuotientMap_affineLine.lift_comp E.affineSphInv
    E.factorsThrough_affineSphInv) ⟨z, hz⟩

theorem affine_mem (z : E.Tot) : E.affine z ∈ E.affinePart := by
  refine line_mem_affinePart.2 ?_
  change (‖WithLp.toLp 2 (z.vec, (1 : ℂ))‖ : ℂ)⁻¹ • (1 : ℂ) ≠ 0
  exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
    (toLp_ne_zero_of_right _ one_ne_zero)))) one_ne_zero

/-- The affine part is the total space. -/
def affineHomeomorph : E.Tot ≃ₜ E.affinePart where
  toFun z := ⟨E.affine z, E.affine_mem z⟩
  invFun := E.affineInv
  left_inv z := by
    refine (E.affineInv_line _ (E.affine_mem z)).trans (Tot.ext rfl ?_)
    have hc : (‖WithLp.toLp 2 (z.vec, (1 : ℂ))‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (toLp_ne_zero_of_right _ one_ne_zero)))
    change ((‖WithLp.toLp 2 (z.vec, (1 : ℂ))‖ : ℂ)⁻¹ • (1 : ℂ))⁻¹ •
      ((‖WithLp.toLp 2 (z.vec, (1 : ℂ))‖ : ℂ)⁻¹ • z.vec) = z.vec
    rw [smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, rfl⟩ := E.plus.isOrbitMap_line.surjective y
    have hz := line_mem_affinePart.1 hy
    refine Subtype.ext ?_
    change E.affine (E.affineInv ⟨E.plus.line z, hy⟩) = E.plus.line z
    rw [affineInv_line]
    refine (lineOf_eq_line_iff (mem_plus ((E.fiber _).smul_mem _ (E.mem_fiber_sum.1 z.vec_mem).1) 1)
      (toLp_ne_zero_of_right _ one_ne_zero)).2 ⟨rfl, z.vec.snd⁻¹, inv_ne_zero hz, ?_⟩
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    exact (inv_mul_cancel₀ hz).symm
  continuous_toFun := E.affine.continuous.subtype_mk _
  continuous_invFun := E.affineInv.continuous

theorem isEmbedding_affine : IsEmbedding E.affine :=
  IsEmbedding.subtypeVal.comp E.affineHomeomorph.isEmbedding

theorem range_affine : range E.affine = E.affinePart := by
  ext y
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ E.affine_mem z, fun hy ↦ ⟨E.affineInv ⟨y, hy⟩, ?_⟩⟩
  exact congrArg Subtype.val (E.affineHomeomorph.right_inv ⟨y, hy⟩)

/-! ### Excision -/

/-- The pair `(P(E ⊕ ℂ), U)`, where `U` is the complement of the section `[0 : 1]`. -/
abbrev completionPair : TopPair := TopPair.ofSubset (X := TopCat.of E.plus.Projective) E.apexCompl

theorem affine_mem_apexCompl (z : E.Tot) : E.affine z ∈ E.apexCompl ↔ z.vec ≠ 0 :=
  lineOf_mem_apexCompl (mem_plus z.vec_mem 1) (toLp_ne_zero_of_right _ one_ne_zero)

/-- The map of pairs `(E, E − 0) → (P(E ⊕ ℂ), U)`. -/
def affinePairMap : E.thomPair ⟶ E.completionPair :=
  pairHom E.affine fun a ↦ ⟨⟨_, (E.affine_mem_apexCompl a.1).2 a.2⟩, rfl⟩

/-- **Excision** for the projective completion. -/
theorem isIso_affinePairMap (K : Type) [CommRing K] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      E.affinePairMap n) :=
  TopPair.isIso_singularCohomologyMap_of_open_cover E.affinePairMap E.isEmbedding_affine
    (fun z ⟨a, ha⟩ ↦ ⟨⟨z, (E.affine_mem_apexCompl z).1 (ha ▸ a.2)⟩, rfl⟩)
    (fun b : Bool ↦ bif b then E.apexCompl else E.affinePart)
    (fun b ↦ by cases b; exacts [E.isOpen_affinePart, E.isOpen_apexCompl])
    (union_eq_iUnion.symm.trans E.apexCompl_union_affinePart)
    (fun b ↦ by
      cases b
      · exact Or.inr E.range_affine.ge
      · exact Or.inl fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) n

/-! ### The points at infinity -/

theorem infinity_mem (y : E.Projective) : E.inlMap.projMap y ∈ E.apexCompl := by
  obtain ⟨z, rfl⟩ := E.isOrbitMap_line.surjective y
  rw [line_eq_lineOf, FiberMap.projMap_lineOf]
  exact (lineOf_mem_apexCompl _ _).2 z.vec_ne_zero

/-- The map `P(E) → U`, `[v] ↦ [v : 0]`. -/
def infinityMap : C(E.Projective, E.apexCompl) :=
  ⟨fun y ↦ ⟨E.inlMap.projMap y, E.infinity_mem y⟩, E.inlMap.projMap.continuous.subtype_mk _⟩

/-- The unit vectors over the complement of the section `[0 : 1]`. -/
abbrev ApexSph : Set E.plus.Sph := E.plus.line ⁻¹' E.apexCompl

/-- The projection of the unit vectors onto the complement of the section `[0 : 1]`. -/
def apexLine : C(E.ApexSph, E.apexCompl) :=
  ⟨E.apexCompl.restrictPreimage E.plus.line, E.plus.line.continuous.restrictPreimage⟩

theorem isOpenQuotientMap_apexLine : IsOpenQuotientMap E.apexLine :=
  JoinBorel.isOpenQuotientMap_restrictPreimage
    E.plus.isOrbitMap_line.isOpenQuotientMap E.apexCompl

variable {E} in
theorem ApexSph.fst_mem (z : E.ApexSph) : z.1.vec.fst ∈ E.fiber z.1.pt :=
  (E.mem_fiber_sum.1 z.1.vec_mem).1

variable {E} in
theorem ApexSph.fst_ne_zero (z : E.ApexSph) : z.1.vec.fst ≠ 0 := line_mem_apexCompl.1 z.2

/-- The map `(v, t) ↦ [v]` on the unit vectors. -/
def apexSphProj : C(E.ApexSph, E.Projective) :=
  ⟨fun z ↦ lineOf z.1.pt z.1.vec.fst (ApexSph.fst_mem z) (ApexSph.fst_ne_zero z),
    continuous_lineOf (Sph.continuous_pt.comp continuous_subtype_val)
      (E.continuous_fst_vec.comp continuous_subtype_val) _ _⟩

theorem factorsThrough_apexSphProj : Function.FactorsThrough E.apexSphProj E.apexLine := by
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
  obtain ⟨g, rfl⟩ := (E.plus.isOrbitMap_line.eq_iff z z').1 (congrArg Subtype.val h)
  exact lineOf_smul (ApexSph.fst_mem ⟨g • z', hz⟩) (ApexSph.fst_ne_zero ⟨g • z', hz⟩)
    (ApexSph.fst_mem ⟨z', hz'⟩) (ApexSph.fst_ne_zero ⟨z', hz'⟩) rfl (Circle.coe_ne_zero g) rfl

/-- The map `U → P(E)`, `[v : t] ↦ [v]`. -/
def apexProj : C(E.apexCompl, E.Projective) :=
  E.isOpenQuotientMap_apexLine.isQuotientMap.lift E.apexSphProj E.factorsThrough_apexSphProj

theorem apexProj_apexLine (z : E.ApexSph) : E.apexProj (E.apexLine z) = E.apexSphProj z :=
  DFunLike.congr_fun (E.isOpenQuotientMap_apexLine.isQuotientMap.lift_comp E.apexSphProj
    E.factorsThrough_apexSphProj) z

/-- The homotopy `(s, (v, t)) ↦ [v : s t]` on the unit vectors. -/
def apexSphHomotopy : C(unitInterval × E.ApexSph, E.apexCompl) where
  toFun z := ⟨E.homLeft z.2.1.pt z.2.1.vec.fst (ApexSph.fst_mem z.2) (ApexSph.fst_ne_zero z.2)
      ((z.1.1 : ℂ) * z.2.1.vec.snd), (lineOf_mem_apexCompl (mem_plus (ApexSph.fst_mem z.2) _)
        (toLp_ne_zero_of_left (ApexSph.fst_ne_zero z.2) _)).2 (ApexSph.fst_ne_zero z.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_lineOf (Sph.continuous_pt.comp
      (continuous_subtype_val.comp continuous_snd)) ((WithLp.prod_continuous_toLp 2 V ℂ).comp
        (Continuous.prodMk ?_ (Continuous.mul ?_ ?_))) _ _) _
    · exact E.continuous_fst_vec.comp (continuous_subtype_val.comp continuous_snd)
    · exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    · exact E.continuous_snd_vec.comp (continuous_subtype_val.comp continuous_snd)

/-- The product of the interval with the projection onto the complement of the section. -/
def prodApexLine : C(unitInterval × E.ApexSph, unitInterval × E.apexCompl) :=
  (ContinuousMap.id _).prodMap E.apexLine

theorem isQuotientMap_prodApexLine : IsQuotientMap E.prodApexLine :=
  (IsOpenQuotientMap.id.prodMap E.isOpenQuotientMap_apexLine).isQuotientMap

theorem factorsThrough_apexSphHomotopy :
    Function.FactorsThrough E.apexSphHomotopy E.prodApexLine := by
  rintro ⟨s, z, hz⟩ ⟨s', z', hz'⟩ h
  obtain rfl : s = s' := congrArg Prod.fst h
  obtain ⟨g, rfl⟩ := (E.plus.isOrbitMap_line.eq_iff z z').1 (congrArg (fun y ↦ y.2.1) h)
  let u : E.ApexSph := ⟨g • z', hz⟩
  let u' : E.ApexSph := ⟨z', hz'⟩
  refine Subtype.ext (lineOf_smul (mem_plus (ApexSph.fst_mem u) _)
    (toLp_ne_zero_of_left (ApexSph.fst_ne_zero u) _) (mem_plus (ApexSph.fst_mem u') _)
    (toLp_ne_zero_of_left (ApexSph.fst_ne_zero u') _) rfl (Circle.coe_ne_zero g) ?_)
  refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
  exact mul_left_comm (s.1 : ℂ) (g : ℂ) z'.vec.snd

/-- The homotopy `(s, [v : t]) ↦ [v : s t]` of `U`. -/
def apexHomotopyMap : C(unitInterval × E.apexCompl, E.apexCompl) :=
  E.isQuotientMap_prodApexLine.lift E.apexSphHomotopy E.factorsThrough_apexSphHomotopy

theorem apexHomotopyMap_apexLine (s : unitInterval) (z : E.ApexSph) :
    E.apexHomotopyMap (s, E.apexLine z) = E.apexSphHomotopy (s, z) :=
  DFunLike.congr_fun (E.isQuotientMap_prodApexLine.lift_comp E.apexSphHomotopy
    E.factorsThrough_apexSphHomotopy) (s, z)

/-- **The set `U` is deformed into the points `[v : 0]`.** -/
theorem homotopic_infinityMap : (E.infinityMap.comp E.apexProj).Homotopic (.id E.apexCompl) := by
  refine ⟨⟨E.apexHomotopyMap, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := E.isOpenQuotientMap_apexLine.surjective y
    refine (E.apexHomotopyMap_apexLine 0 z).trans (Subtype.ext ?_)
    refine Eq.trans ?_ (congrArg E.inlMap.projMap (E.apexProj_apexLine z)).symm
    refine Eq.trans ?_ (E.inlMap.projMap_lineOf _ _ (ApexSph.fst_mem z)
      (ApexSph.fst_ne_zero z)).symm
    refine lineOf_smul (mem_plus (ApexSph.fst_mem z) _)
      (toLp_ne_zero_of_left (ApexSph.fst_ne_zero z) _) _ _ rfl one_ne_zero ?_
    refine WithLp.ofLp_injective 2 (Prod.ext (one_smul ℂ _).symm ?_)
    change ((0 : ℝ) : ℂ) * _ = (1 : ℂ) • (0 : ℂ)
    rw [Complex.ofReal_zero, zero_mul, smul_zero]
  · obtain ⟨z, rfl⟩ := E.isOpenQuotientMap_apexLine.surjective y
    refine (E.apexHomotopyMap_apexLine 1 z).trans (Subtype.ext ?_)
    refine (lineOf_eq_line_iff (mem_plus (ApexSph.fst_mem z) _)
      (toLp_ne_zero_of_left (ApexSph.fst_ne_zero z) _)).2 ⟨rfl, 1, one_ne_zero, ?_⟩
    refine WithLp.ofLp_injective 2 (Prod.ext (one_smul ℂ _).symm ?_)
    change ((1 : ℝ) : ℂ) * _ = (1 : ℂ) • _
    rw [Complex.ofReal_one, one_mul, one_smul]
    rfl

/-- **The restriction `H*(U) → H*(P(E))` is injective.** -/
theorem injective_infinityMap (K : Type) [CommRing K] (n : ℕ) : Function.Injective
    (cohomologyMap (K := K) (TopCat.ofHom E.infinityMap) n) := by
  refine Function.LeftInverse.injective (g := cohomologyMap (TopCat.ofHom E.apexProj) n) fun x ↦ ?_
  rw [← cohomologyMap_comp]
  obtain ⟨H⟩ := E.homotopic_infinityMap
  exact (ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom (E.infinityMap.comp E.apexProj)) (g := TopCat.ofHom (.id E.apexCompl)) H
    (ModuleCat.of K K) K (ModuleCat.of K K) n) x).trans (cohomologyMap_id n x)

end ComplexProjectionBundle

end TopComb
