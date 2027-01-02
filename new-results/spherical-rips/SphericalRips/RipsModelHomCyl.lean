import SphericalRips.RipsModelHomWang

/-!
# The double mapping cylinder and its Mayer–Vietoris cover

For maps `f : A → M` and `g : A → Q` the double mapping cylinder (the homotopy pushout
`M ∪^h_A Q` of the manuscript, Section `sec:marked`) is the quotient

`DMC f g = (M ⊔ A × [0, 1] ⊔ Q) / ((a, 0) ∼ f a, (a, 1) ∼ g a)`.

The height `level : DMC f g → [0, 1]` is continuous, and the open sets `U = {level < 2/3}` and
`V = {level > 1/3}` cover it. They deformation retract onto `M`, onto `Q` and, for `U ∩ V`, onto
`A × {1/2}`; the retractions `U → M`, `V → Q` and `U ∩ V → A` (`retM`, `retQ`, `retA`) and the
inclusions (`inM`, `inQ`, `inA`) are mutually inverse homotopy equivalences, and `A → U ∩ V → U →
M` is `f`, `A → U ∩ V → V → Q` is `g`. This is the input of the Mayer–Vietoris sequence
`⋯ → H_k(A) → H_k(M) ⊕ H_k(Q) → H_k(W) → H_{k-1}(A) → ⋯` of the homotopy pushout.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology Set unitInterval

namespace SphericalRips.ModelHom

variable {A M Q : Type} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace Q]

/-- The disjoint union `M ⊔ A × [0, 1] ⊔ Q`. -/
abbrev DPre (A M Q : Type) : Type := M ⊕ (A × I) ⊕ Q

/-- The gluing relation of the double mapping cylinder. -/
inductive DRel (f : A → M) (g : A → Q) : DPre A M Q → DPre A M Q → Prop
  | left (a : A) : DRel f g (Sum.inr (Sum.inl (a, 0))) (Sum.inl (f a))
  | right (a : A) : DRel f g (Sum.inr (Sum.inl (a, 1))) (Sum.inr (Sum.inr (g a)))

/-- **The double mapping cylinder** `M ∪^h_A Q` of `M ←f A →g Q`. -/
def DMC (f : C(A, M)) (g : C(A, Q)) : Type := Quot (DRel f g)

namespace DMC

variable (f : C(A, M)) (g : C(A, Q))

instance : TopologicalSpace (DMC f g) := inferInstanceAs (TopologicalSpace (Quot (DRel f g)))

/-- The quotient map. -/
def π : DPre A M Q → DMC f g := Quot.mk _

theorem continuous_π : Continuous (π f g) := continuous_quot_mk

theorem isQuotientMap_π : IsQuotientMap (π f g) := isQuotientMap_quot_mk

variable {f g}

/-- The point of `M`. -/
def ofM (m : M) : DMC f g := π f g (Sum.inl m)
/-- The point `(a, t)` of the cylinder. -/
def ofA (a : A) (t : I) : DMC f g := π f g (Sum.inr (Sum.inl (a, t)))
/-- The point of `Q`. -/
def ofQ (q : Q) : DMC f g := π f g (Sum.inr (Sum.inr q))

theorem ofA_zero (a : A) : ofA (f := f) (g := g) a 0 = ofM (f a) := Quot.sound (DRel.left a)
theorem ofA_one (a : A) : ofA (f := f) (g := g) a 1 = ofQ (g a) := Quot.sound (DRel.right a)

/-! ### The height -/

/-- The height on the disjoint union. -/
def levelPre : DPre A M Q → ℝ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun p ↦ (p.2 : ℝ)) fun _ ↦ 1)

theorem continuous_levelPre : Continuous (levelPre (A := A) (M := M) (Q := Q)) :=
  continuous_const.sumElim ((continuous_subtype_val.comp continuous_snd).sumElim continuous_const)

variable (f g) in
/-- The height `level : DMC f g → [0, 1]`. -/
def level : DMC f g → ℝ := Quot.lift levelPre (by
  rintro _ _ (⟨a⟩ | ⟨a⟩) <;> simp [levelPre])

theorem level_π (p : DPre A M Q) : level f g (π f g p) = levelPre p := rfl

theorem continuous_level : Continuous (level f g) := continuous_quot_lift _ continuous_levelPre

variable (f g) in
/-- The open set `{level < 2/3}`, which retracts onto `M`. -/
def U : Set (DMC f g) := {w | level f g w < 2 / 3}
variable (f g) in
/-- The open set `{level > 1/3}`, which retracts onto `Q`. -/
def V : Set (DMC f g) := {w | 1 / 3 < level f g w}

theorem isOpen_U : IsOpen (U f g) := isOpen_lt continuous_level continuous_const
theorem isOpen_V : IsOpen (V f g) := isOpen_lt continuous_const continuous_level
theorem U_union_V : U f g ∪ V f g = univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  by_cases h : level f g w < 2 / 3
  · exact Or.inl h
  · exact Or.inr (show 1 / 3 < level f g w by linarith [not_lt.1 h])

/-! ### Continuity on subsets of a disjoint union -/

/-- A function on a subset of `X ⊕ Y` is continuous if its restrictions to the parts in `X` and
in `Y` are. -/
theorem continuous_subtype_sum {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {s : Set (X ⊕ Y)} {h : s → Z}
    (h₁ : Continuous fun x : Sum.inl ⁻¹' s ↦ h ⟨Sum.inl x.1, x.2⟩)
    (h₂ : Continuous fun y : Sum.inr ⁻¹' s ↦ h ⟨Sum.inr y.1, y.2⟩) : Continuous h := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x | y, hp⟩
  · have e := s.restrictPreimage_isOpenEmbedding (IsOpenEmbedding.inl (X := X) (Y := Y))
    exact (e.continuousAt_iff (x := ⟨x, hp⟩)).1 h₁.continuousAt
  · have e := s.restrictPreimage_isOpenEmbedding (IsOpenEmbedding.inr (X := X) (Y := Y))
    exact (e.continuousAt_iff (x := ⟨y, hp⟩)).1 h₂.continuousAt

/-! ### The retractions -/

variable (f g) in
/-- The retraction of `U` to `M`, as a partial map on the double mapping cylinder. -/
def retMOpt : DMC f g → Option M := Quot.lift
  (Sum.elim (fun m ↦ some m) (Sum.elim (fun p ↦ if (p.2 : ℝ) < 2 / 3 then some (f p.1) else none)
    fun _ ↦ none)) (by
  rintro _ _ (⟨a⟩ | ⟨a⟩) <;> norm_num)

variable (f g) in
/-- The retraction of `V` to `Q`, as a partial map on the double mapping cylinder. -/
def retQOpt : DMC f g → Option Q := Quot.lift
  (Sum.elim (fun _ ↦ none) (Sum.elim (fun p ↦ if 1 / 3 < (p.2 : ℝ) then some (g p.1) else none)
    fun q ↦ some q)) (by
  rintro _ _ (⟨a⟩ | ⟨a⟩) <;> norm_num)

variable (f g) in
/-- The retraction of `U ∩ V` to `A`, as a partial map on the double mapping cylinder. -/
def retAOpt : DMC f g → Option A := Quot.lift
  (Sum.elim (fun _ ↦ none)
    (Sum.elim (fun p ↦ if 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3 then some p.1 else none)
    fun _ ↦ none)) (by
  rintro _ _ (⟨a⟩ | ⟨a⟩) <;> norm_num)

theorem isSome_retMOpt (w : DMC f g) (hw : w ∈ U f g) : (retMOpt f g w).isSome := by
  induction w using Quot.ind with
  | mk p =>
    rcases p with m | ⟨a, t⟩ | q
    · rfl
    · have : (t : ℝ) < 2 / 3 := hw
      simp [retMOpt, this]
    · have h : (1 : ℝ) < 2 / 3 := hw
      norm_num at h

theorem isSome_retQOpt (w : DMC f g) (hw : w ∈ V f g) : (retQOpt f g w).isSome := by
  induction w using Quot.ind with
  | mk p =>
    rcases p with m | ⟨a, t⟩ | q
    · have h : (1 / 3 : ℝ) < 0 := hw
      norm_num at h
    · have : (3 : ℝ)⁻¹ < t := by
        have h0 : 1 / 3 < (t : ℝ) := hw
        rwa [one_div] at h0
      simp [retQOpt, this]
    · rfl

theorem isSome_retAOpt (w : DMC f g) (hw : w ∈ U f g ∩ V f g) : (retAOpt f g w).isSome := by
  induction w using Quot.ind with
  | mk p =>
    rcases p with m | ⟨a, t⟩ | q
    · have h : (1 / 3 : ℝ) < 0 := hw.2
      norm_num at h
    · have h1 : (t : ℝ) < 2 / 3 := hw.1
      have h2 : (3 : ℝ)⁻¹ < t := by
        have h0 : 1 / 3 < (t : ℝ) := hw.2
        rwa [one_div] at h0
      simp [retAOpt, h1, h2]
    · have h : (1 : ℝ) < 2 / 3 := hw.1
      norm_num at h

variable (f g) in
/-- The retraction `U → M`: `[m] ↦ m`, `[a, t] ↦ f a`. -/
def retMFun (w : U f g) : M := (retMOpt f g w.1).get (isSome_retMOpt w.1 w.2)
variable (f g) in
/-- The retraction `V → Q`: `[q] ↦ q`, `[a, t] ↦ g a`. -/
def retQFun (w : V f g) : Q := (retQOpt f g w.1).get (isSome_retQOpt w.1 w.2)
variable (f g) in
/-- The retraction `U ∩ V → A`: `[a, t] ↦ a`. -/
def retAFun (w : (U f g ∩ V f g : Set (DMC f g))) : A :=
  (retAOpt f g w.1).get (isSome_retAOpt w.1 w.2)

theorem retMFun_ofM (m : M) (h : ofM (f := f) (g := g) m ∈ U f g) : retMFun f g ⟨_, h⟩ = m := rfl

theorem retMFun_ofA (a : A) (t : I) (h : ofA (f := f) (g := g) a t ∈ U f g) :
    retMFun f g ⟨_, h⟩ = f a := by
  have ht : (t : ℝ) < 2 / 3 := h
  simp [retMFun, retMOpt, ofA, π, ht]

theorem retQFun_ofQ (q : Q) (h : ofQ (f := f) (g := g) q ∈ V f g) : retQFun f g ⟨_, h⟩ = q := rfl

theorem retQFun_ofA (a : A) (t : I) (h : ofA (f := f) (g := g) a t ∈ V f g) :
    retQFun f g ⟨_, h⟩ = g a := by
  have ht : (3 : ℝ)⁻¹ < t := by
        have h0 : 1 / 3 < (t : ℝ) := h
        rwa [one_div] at h0
  simp [retQFun, retQOpt, ofA, π, ht]

theorem retAFun_ofA (a : A) (t : I) (h : ofA (f := f) (g := g) a t ∈ U f g ∩ V f g) :
    retAFun f g ⟨_, h⟩ = a := by
  have h1 : (t : ℝ) < 2 / 3 := h.1
  have h2 : (3 : ℝ)⁻¹ < t := by
        have h0 : 1 / 3 < (t : ℝ) := h.2
        rwa [one_div] at h0
  simp [retAFun, retAOpt, ofA, π, h1, h2]

/-! ### Continuity of the retractions -/

theorem continuous_of_isEmpty' {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [IsEmpty X] (h : X → Z) : Continuous h :=
  continuous_iff_continuousAt.2 fun x ↦ isEmptyElim x

theorem continuous_retMFun : Continuous (retMFun f g) := by
  rw [((isQuotientMap_π f g).restrictPreimage_isOpen isOpen_U).continuous_iff]
  refine continuous_subtype_sum ?_ (continuous_subtype_sum ?_ ?_)
  · exact continuous_subtype_val.congr fun x ↦ (retMFun_ofM x.1 _).symm
  · exact (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).congr fun x ↦
      (retMFun_ofA x.1.1 x.1.2 _).symm
  · have : IsEmpty (Sum.inr ⁻¹' (Sum.inr ⁻¹' (π f g ⁻¹' U f g)) : Set Q) :=
      ⟨fun ⟨q, hq⟩ ↦ by have h : (1 : ℝ) < 2 / 3 := hq; norm_num at h⟩
    exact continuous_of_isEmpty' _

theorem continuous_retQFun : Continuous (retQFun f g) := by
  rw [((isQuotientMap_π f g).restrictPreimage_isOpen isOpen_V).continuous_iff]
  refine continuous_subtype_sum ?_ (continuous_subtype_sum ?_ ?_)
  · have : IsEmpty (Sum.inl ⁻¹' (π f g ⁻¹' V f g) : Set M) :=
      ⟨fun ⟨m, hm⟩ ↦ by have h : (1 / 3 : ℝ) < 0 := hm; norm_num at h⟩
    exact continuous_of_isEmpty' _
  · exact (g.continuous.comp (continuous_fst.comp continuous_subtype_val)).congr fun x ↦
      (retQFun_ofA x.1.1 x.1.2 _).symm
  · exact continuous_subtype_val.congr fun x ↦ (retQFun_ofQ x.1 _).symm

theorem continuous_retAFun : Continuous (retAFun f g) := by
  rw [((isQuotientMap_π f g).restrictPreimage_isOpen (isOpen_U.inter isOpen_V)).continuous_iff]
  refine continuous_subtype_sum ?_ (continuous_subtype_sum ?_ ?_)
  · have : IsEmpty (Sum.inl ⁻¹' (π f g ⁻¹' (U f g ∩ V f g)) : Set M) :=
      ⟨fun ⟨m, hm⟩ ↦ by have h : (1 / 3 : ℝ) < 0 := hm.2; norm_num at h⟩
    exact continuous_of_isEmpty' _
  · exact (continuous_fst.comp continuous_subtype_val).congr fun x ↦
      (retAFun_ofA x.1.1 x.1.2 _).symm
  · have : IsEmpty (Sum.inr ⁻¹' (Sum.inr ⁻¹' (π f g ⁻¹' (U f g ∩ V f g))) : Set Q) :=
      ⟨fun ⟨q, hq⟩ ↦ by have h : (1 : ℝ) < 2 / 3 := hq.1; norm_num at h⟩
    exact continuous_of_isEmpty' _

/-! ### Reparametrizing the cylinder coordinate -/

/-- Replace the cylinder coordinate `t` by `φ s t`. -/
def reparamPre (φ : I → I → I) (s : I) : DPre A M Q → DPre A M Q :=
  Sum.elim Sum.inl (Sum.elim (fun p ↦ Sum.inr (Sum.inl (p.1, φ s p.2))) fun q ↦ Sum.inr (Sum.inr q))

theorem continuous_reparamPre {φ : I → I → I} (hφ : Continuous fun p : I × I ↦ φ p.1 p.2) :
    Continuous fun p : I × DPre A M Q ↦ reparamPre φ p.1 p.2 := by
  let G : I × (A × I) ⊕ I × Q → DPre A M Q :=
    Sum.elim (fun p ↦ Sum.inr (Sum.inl (p.2.1, φ p.1 p.2.2))) fun p ↦ Sum.inr (Sum.inr p.2)
  have hG : Continuous G := by
    refine Continuous.sumElim ?_ ?_
    · exact continuous_inr.comp (continuous_inl.comp ((continuous_fst.comp continuous_snd).prodMk
        (hφ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    · exact continuous_inr.comp (continuous_inr.comp continuous_snd)
  let F : I × M ⊕ I × (A × I ⊕ Q) → DPre A M Q :=
    Sum.elim (fun p ↦ Sum.inl p.2) (G ∘ Homeomorph.prodSumDistrib)
  have hF : Continuous F :=
    (continuous_inl.comp continuous_snd).sumElim (hG.comp Homeomorph.prodSumDistrib.continuous)
  have : (fun p : I × DPre A M Q ↦ reparamPre φ p.1 p.2) = F ∘ Homeomorph.prodSumDistrib := by
    funext ⟨s, p⟩
    rcases p with m | ⟨a, t⟩ | q <;> rfl
  rw [this]
  exact hF.comp Homeomorph.prodSumDistrib.continuous

variable (f g) in
/-- The reparametrization `[p] ↦ [p with t replaced by φ s t]` of the double mapping cylinder,
for `φ s 0 = 0` and `φ s 1 = 1`. -/
def reparam (φ : I → I → I) (h0 : ∀ s, φ s 0 = 0) (h1 : ∀ s, φ s 1 = 1) (p : I × DMC f g) :
    DMC f g :=
  Quot.lift (fun q ↦ π f g (reparamPre φ p.1 q)) (by
    rintro _ _ (⟨a⟩ | ⟨a⟩)
    · change ofA a (φ p.1 0) = ofM (f a)
      rw [h0]; exact ofA_zero a
    · change ofA a (φ p.1 1) = ofQ (g a)
      rw [h1]; exact ofA_one a) p.2

theorem continuous_reparam {φ : I → I → I} (hφ : Continuous fun p : I × I ↦ φ p.1 p.2)
    (h0 : ∀ s, φ s 0 = 0) (h1 : ∀ s, φ s 1 = 1) : Continuous (reparam f g φ h0 h1) :=
  (isQuotientMap_π f g).continuous_lift_prod_right
    ((continuous_π f g).comp (continuous_reparamPre hφ))

@[simp] theorem reparam_ofM (φ : I → I → I) (h0 h1) (s : I) (m : M) :
    reparam f g φ h0 h1 (s, ofM m) = ofM m := rfl
@[simp] theorem reparam_ofA (φ : I → I → I) (h0 h1) (s : I) (a : A) (t : I) :
    reparam f g φ h0 h1 (s, ofA a t) = ofA a (φ s t) := rfl
@[simp] theorem reparam_ofQ (φ : I → I → I) (h0 h1) (s : I) (q : Q) :
    reparam f g φ h0 h1 (s, ofQ q) = ofQ q := rfl

@[simp] theorem level_ofM (m : M) : level f g (ofM m) = 0 := rfl
@[simp] theorem level_ofA (a : A) (t : I) : level f g (ofA a t) = t := rfl
@[simp] theorem level_ofQ (q : Q) : level f g (ofQ q) = 1 := rfl

theorem DMC_ind {P : DMC f g → Prop} (hM : ∀ m, P (ofM m)) (hA : ∀ a t, P (ofA a t))
    (hQ : ∀ q, P (ofQ q)) (w : DMC f g) : P w := by
  induction w using Quot.ind with
  | mk p =>
    rcases p with m | ⟨a, t⟩ | q
    exacts [hM m, hA a t, hQ q]

/-! ### The three deformations -/

theorem den_pos (s : I) : 0 < 1 - 2 / 3 * (s : ℝ) := by nlinarith [s.2.2]

/-- Lowering the cylinder coordinate: at time one, `[0, 2/3]` is pushed to `0`. -/
def downφ (s t : I) : I := Set.projIcc 0 1 zero_le_one ((t - 2 / 3 * s) / (1 - 2 / 3 * s))
/-- Raising the cylinder coordinate: at time one, `[1/3, 1]` is pushed to `1`. -/
def upφ (s t : I) : I := Set.projIcc 0 1 zero_le_one (t / (1 - 2 / 3 * s))
/-- The profile of the middle deformation: `0` at `0`, `1/2` on `[1/3, 2/3]`, `1` at `1`. -/
def midProfile (t : ℝ) : ℝ := 1 / 2 + 3 / 2 * (max 0 (t - 2 / 3) + min 0 (t - 1 / 3))
/-- Centring the cylinder coordinate: at time one, `[1/3, 2/3]` is pushed to `1/2`. -/
def midφ (s t : I) : I := Set.projIcc 0 1 zero_le_one ((1 - s) * t + s * midProfile t)

theorem continuous_den : Continuous fun p : I × I ↦ 1 - 2 / 3 * (p.1 : ℝ) :=
  continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))

theorem continuous_downφ : Continuous fun p : I × I ↦ downφ p.1 p.2 :=
  continuous_projIcc.comp (Continuous.div ((continuous_subtype_val.comp continuous_snd).sub
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) continuous_den
    fun p ↦ (den_pos p.1).ne')
theorem continuous_upφ : Continuous fun p : I × I ↦ upφ p.1 p.2 :=
  continuous_projIcc.comp (Continuous.div (continuous_subtype_val.comp continuous_snd)
    continuous_den fun p ↦ (den_pos p.1).ne')
theorem continuous_midφ : Continuous fun p : I × I ↦ midφ p.1 p.2 :=
  continuous_projIcc.comp (by unfold midProfile; fun_prop)

theorem coe_projIcc' (x : ℝ) : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = max 0 (min 1 x) :=
  Set.coe_projIcc _ _ _ _

theorem downφ_zero_left (t : I) : downφ 0 t = t := Subtype.ext (by
  rw [downφ, coe_projIcc']; simp [t.2.1, t.2.2])
theorem downφ_t0 (s : I) : downφ s 0 = 0 := Subtype.ext (by
  rw [downφ, coe_projIcc']
  have := den_pos s
  have : (0 - 2 / 3 * (s : ℝ)) / (1 - 2 / 3 * s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [s.2.1]) this.le
  simp only [Icc.coe_zero]
  exact max_eq_left (min_le_of_right_le this))
theorem downφ_t1 (s : I) : downφ s 1 = 1 := Subtype.ext (by
  rw [downφ, coe_projIcc', Icc.coe_one, div_self (den_pos s).ne']; simp)
theorem downφ_le (s t : I) : (downφ s t : ℝ) ≤ t := by
  rw [downφ, coe_projIcc']
  have hd := den_pos s
  have : (t - 2 / 3 * (s : ℝ)) / (1 - 2 / 3 * s) ≤ t := by
    rw [div_le_iff₀ hd]; nlinarith [s.2.1, t.2.2]
  exact max_le t.2.1 (min_le_of_right_le this)
theorem downφ_one (t : I) (ht : (t : ℝ) < 2 / 3) : downφ 1 t = 0 := Subtype.ext (by
  rw [downφ, coe_projIcc', Icc.coe_one, Icc.coe_zero]
  have : ((t : ℝ) - 2 / 3 * 1) / (1 - 2 / 3 * 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  exact max_eq_left (min_le_of_right_le this))

theorem upφ_zero_left (t : I) : upφ 0 t = t := Subtype.ext (by
  rw [upφ, coe_projIcc']; simp [t.2.1, t.2.2])
theorem upφ_t0 (s : I) : upφ s 0 = 0 := Subtype.ext (by rw [upφ, coe_projIcc']; simp)
theorem upφ_t1 (s : I) : upφ s 1 = 1 := Subtype.ext (by
  rw [upφ, coe_projIcc', Icc.coe_one]
  have hd := den_pos s
  have : 1 ≤ 1 / (1 - 2 / 3 * (s : ℝ)) := by rw [le_div_iff₀ hd]; nlinarith [s.2.1]
  rw [min_eq_left this]; simp)
theorem le_upφ (s t : I) : (t : ℝ) ≤ upφ s t := by
  rw [upφ, coe_projIcc']
  have hd := den_pos s
  have : (t : ℝ) ≤ t / (1 - 2 / 3 * s) := by rw [le_div_iff₀ hd]; nlinarith [s.2.1, t.2.1]
  exact le_max_of_le_right (le_min t.2.2 this)
theorem upφ_one (t : I) (ht : 1 / 3 < (t : ℝ)) : upφ 1 t = 1 := Subtype.ext (by
  rw [upφ, coe_projIcc', Icc.coe_one]
  have : 1 ≤ (t : ℝ) / (1 - 2 / 3 * 1) := by rw [le_div_iff₀ (by norm_num)]; linarith
  rw [min_eq_left this]; simp)

theorem midProfile_zero : midProfile 0 = 0 := by norm_num [midProfile]
theorem midProfile_one : midProfile 1 = 1 := by norm_num [midProfile]
theorem midProfile_of_mem {t : ℝ} (h1 : 1 / 3 < t) (h2 : t < 2 / 3) : midProfile t = 1 / 2 := by
  rw [midProfile, max_eq_left (by linarith), min_eq_left (by linarith)]; norm_num

theorem midφ_zero_left (t : I) : midφ 0 t = t := Subtype.ext (by
  rw [midφ, coe_projIcc']; simp [t.2.1, t.2.2])
theorem midφ_t0 (s : I) : midφ s 0 = 0 := Subtype.ext (by
  rw [midφ, coe_projIcc']; simp [midProfile_zero])
theorem midφ_t1 (s : I) : midφ s 1 = 1 := Subtype.ext (by
  rw [midφ, coe_projIcc']; simp [midProfile_one])
theorem midφ_mem (s t : I) (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3) :
    1 / 3 < (midφ s t : ℝ) ∧ (midφ s t : ℝ) < 2 / 3 := by
  rw [midφ, coe_projIcc', midProfile_of_mem h1 h2]
  have hs := s.2
  have e1 : 1 / 3 < (1 - (s : ℝ)) * t + s * (1 / 2) := by nlinarith [hs.1, hs.2]
  have e2 : (1 - (s : ℝ)) * t + s * (1 / 2) < 2 / 3 := by nlinarith [hs.1, hs.2]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  exact ⟨e1, e2⟩
theorem midφ_one (t : I) (h1 : 1 / 3 < (t : ℝ)) (h2 : (t : ℝ) < 2 / 3) :
    (midφ 1 t : ℝ) = 1 / 2 := by
  rw [midφ, coe_projIcc', midProfile_of_mem h1 h2]; norm_num

/-! ### The homotopy equivalences -/

theorem reparam_zero {φ : I → I → I} (h0 h1) (hφ : ∀ t, φ 0 t = t) (w : DMC f g) :
    reparam f g φ h0 h1 (0, w) = w := by
  induction w using DMC_ind with
  | hM m => rfl
  | hA a t => rw [reparam_ofA, hφ]
  | hQ q => rfl

/-- The inclusion `M → U`. -/
def inM : C(M, U f g) := ⟨fun m ↦ ⟨ofM m, show (0 : ℝ) < 2 / 3 by norm_num⟩,
  ((continuous_π f g).comp continuous_inl).subtype_mk _⟩
/-- The inclusion `Q → V`. -/
def inQ : C(Q, V f g) := ⟨fun q ↦ ⟨ofQ q, show (1 / 3 : ℝ) < 1 by norm_num⟩,
  ((continuous_π f g).comp (continuous_inr.comp continuous_inr)).subtype_mk _⟩
/-- The midpoint `1/2` of the cylinder coordinate. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
/-- The inclusion `A → U ∩ V`, `a ↦ [a, 1/2]`. -/
def inA : C(A, (U f g ∩ V f g : Set (DMC f g))) :=
  ⟨fun a ↦ ⟨ofA a half, show (1 / 2 : ℝ) < 2 / 3 by norm_num, show (1 / 3 : ℝ) < 1 / 2 by norm_num⟩,
    ((continuous_π f g).comp (continuous_inr.comp (continuous_inl.comp
      (continuous_id.prodMk continuous_const)))).subtype_mk _⟩
/-- The retraction `U → M`. -/
def retM : C(U f g, M) := ⟨retMFun f g, continuous_retMFun⟩
/-- The retraction `V → Q`. -/
def retQ : C(V f g, Q) := ⟨retQFun f g, continuous_retQFun⟩
/-- The retraction `U ∩ V → A`. -/
def retA : C((U f g ∩ V f g : Set (DMC f g)), A) := ⟨retAFun f g, continuous_retAFun⟩

theorem down_mem (s : I) (w : DMC f g) (hw : w ∈ U f g) :
    reparam f g downφ downφ_t0 downφ_t1 (s, w) ∈ U f g := by
  change level f g _ < 2 / 3
  refine lt_of_le_of_lt ?_ hw
  induction w using DMC_ind with
  | hM m => exact le_rfl
  | hA a t => exact downφ_le s t
  | hQ q => exact le_rfl

theorem down_one (w : DMC f g) (hw : w ∈ U f g) :
    reparam f g downφ downφ_t0 downφ_t1 (1, w) = ofM (retMFun f g ⟨w, hw⟩) := by
  revert hw
  induction w using DMC_ind with
  | hM m => intro _; rfl
  | hA a t =>
    intro hw
    rw [retMFun_ofA, reparam_ofA, downφ_one t hw, ofA_zero]
  | hQ q =>
    intro hw
    have h : (1 : ℝ) < 2 / 3 := hw
    norm_num at h

theorem up_mem (s : I) (w : DMC f g) (hw : w ∈ V f g) :
    reparam f g upφ upφ_t0 upφ_t1 (s, w) ∈ V f g := by
  change 1 / 3 < level f g _
  refine lt_of_lt_of_le hw ?_
  induction w using DMC_ind with
  | hM m => exact le_rfl
  | hA a t => exact le_upφ s t
  | hQ q => exact le_rfl

theorem up_one (w : DMC f g) (hw : w ∈ V f g) :
    reparam f g upφ upφ_t0 upφ_t1 (1, w) = ofQ (retQFun f g ⟨w, hw⟩) := by
  revert hw
  induction w using DMC_ind with
  | hM m =>
    intro hw
    have h : (1 / 3 : ℝ) < 0 := hw
    norm_num at h
  | hA a t =>
    intro hw
    rw [retQFun_ofA, reparam_ofA, upφ_one t hw, ofA_one]
  | hQ q => intro _; rfl

theorem mid_mem (s : I) (w : DMC f g) (hw : w ∈ U f g ∩ V f g) :
    reparam f g midφ midφ_t0 midφ_t1 (s, w) ∈ U f g ∩ V f g := by
  revert hw
  induction w using DMC_ind with
  | hM m =>
    intro hw
    have h : (1 / 3 : ℝ) < 0 := hw.2
    norm_num at h
  | hA a t =>
    intro hw
    have h := midφ_mem s t hw.2 hw.1
    exact ⟨h.2, h.1⟩
  | hQ q =>
    intro hw
    have h : (1 : ℝ) < 2 / 3 := hw.1
    norm_num at h

theorem mid_one (w : DMC f g) (hw : w ∈ U f g ∩ V f g) :
    reparam f g midφ midφ_t0 midφ_t1 (1, w) = ofA (retAFun f g ⟨w, hw⟩) half := by
  revert hw
  induction w using DMC_ind with
  | hM m =>
    intro hw
    have h : (1 / 3 : ℝ) < 0 := hw.2
    norm_num at h
  | hA a t =>
    intro hw
    rw [retAFun_ofA, reparam_ofA]
    congr 1
    exact Subtype.ext (midφ_one t hw.2 hw.1)
  | hQ q =>
    intro hw
    have h : (1 : ℝ) < 2 / 3 := hw.1
    norm_num at h

/-- The deformation of `U` onto `M`. -/
def homotopyM : ContinuousMap.Homotopy (ContinuousMap.id (U f g)) ((inM (f := f) (g := g)).comp
    retM) where
  toFun p := ⟨reparam f g downφ downφ_t0 downφ_t1 (p.1, p.2.1), down_mem p.1 p.2.1 p.2.2⟩
  continuous_toFun := ((continuous_reparam continuous_downφ downφ_t0 downφ_t1).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left w := Subtype.ext (reparam_zero downφ_t0 downφ_t1 downφ_zero_left w.1)
  map_one_left w := Subtype.ext (down_one w.1 w.2)

/-- The deformation of `V` onto `Q`. -/
def homotopyQ : ContinuousMap.Homotopy (ContinuousMap.id (V f g)) ((inQ (f := f) (g := g)).comp
    retQ) where
  toFun p := ⟨reparam f g upφ upφ_t0 upφ_t1 (p.1, p.2.1), up_mem p.1 p.2.1 p.2.2⟩
  continuous_toFun := ((continuous_reparam continuous_upφ upφ_t0 upφ_t1).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left w := Subtype.ext (reparam_zero upφ_t0 upφ_t1 upφ_zero_left w.1)
  map_one_left w := Subtype.ext (up_one w.1 w.2)

/-- The deformation of `U ∩ V` onto `A × {1/2}`. -/
def homotopyA : ContinuousMap.Homotopy (ContinuousMap.id (U f g ∩ V f g : Set (DMC f g)))
    ((inA (f := f) (g := g)).comp retA) where
  toFun p := ⟨reparam f g midφ midφ_t0 midφ_t1 (p.1, p.2.1), mid_mem p.1 p.2.1 p.2.2⟩
  continuous_toFun := ((continuous_reparam continuous_midφ midφ_t0 midφ_t1).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left w := Subtype.ext (reparam_zero midφ_t0 midφ_t1 midφ_zero_left w.1)
  map_one_left w := Subtype.ext (mid_one w.1 w.2)

/-- `U` is homotopy equivalent to `M`. -/
def heqM : ContinuousMap.HomotopyEquiv (U f g) M where
  toFun := retM
  invFun := inM
  left_inv := ⟨homotopyM.symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- `V` is homotopy equivalent to `Q`. -/
def heqQ : ContinuousMap.HomotopyEquiv (V f g) Q where
  toFun := retQ
  invFun := inQ
  left_inv := ⟨homotopyQ.symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- `U ∩ V` is homotopy equivalent to `A`. -/
def heqA : ContinuousMap.HomotopyEquiv (U f g ∩ V f g : Set (DMC f g)) A where
  toFun := retA
  invFun := inA
  left_inv := ⟨homotopyA.symm⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id A)
    ext a
    exact retAFun_ofA a half _

theorem retM_comp_inclusion : (retM (f := f) (g := g)).comp
    (ContinuousMap.inclusion Set.inter_subset_left) = f.comp retA := by
  ext ⟨w, hw⟩
  revert hw
  induction w using DMC_ind with
  | hM m =>
    intro hw
    have h : (1 / 3 : ℝ) < 0 := hw.2
    norm_num at h
  | hA a t =>
    intro hw
    change retMFun f g ⟨ofA a t, _⟩ = f (retAFun f g ⟨ofA a t, hw⟩)
    rw [retMFun_ofA, retAFun_ofA]
  | hQ q =>
    intro hw
    have h : (1 : ℝ) < 2 / 3 := hw.1
    norm_num at h

theorem retQ_comp_inclusion : (retQ (f := f) (g := g)).comp
    (ContinuousMap.inclusion Set.inter_subset_right) = g.comp retA := by
  ext ⟨w, hw⟩
  revert hw
  induction w using DMC_ind with
  | hM m =>
    intro hw
    have h : (1 / 3 : ℝ) < 0 := hw.2
    norm_num at h
  | hA a t =>
    intro hw
    change retQFun f g ⟨ofA a t, _⟩ = g (retAFun f g ⟨ofA a t, hw⟩)
    rw [retQFun_ofA, retAFun_ofA]
  | hQ q =>
    intro hw
    have h : (1 : ℝ) < 2 / 3 := hw.1
    norm_num at h

end DMC

end SphericalRips.ModelHom