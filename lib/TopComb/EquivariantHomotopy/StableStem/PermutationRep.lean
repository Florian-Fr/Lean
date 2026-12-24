module

public import TopComb.EquivariantHomotopy.StableStem.IndexMap

/-!
# Embeddings of finite `G`-sets in permutation representations

Let `S` be a finite `G`-set. The complex permutation representation `ℂ^S` consists of the functions
`f : S → ℂ` with `(g f)(s) = f(g⁻¹s)`, with the maximum norm. The characteristic functions of the
points of `S` give a `G`-embedding of `S` in `ℂ^S` whose points have mutual distance `1`. Together
with the radius `1/3` this is an example of the data `TopComb.SeparatedPoints` for the index map of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 156–157.

* `TopComb.SetRep S`: the representation `ℂ^S`; for `S = G/H` it is `TopComb.OrbitRep H`.
* `TopComb.setPoints G S`: the embedding `S → ℂ^S`.
* `TopComb.SeparatedPoints.inr`: the embedding `s ↦ (0, a(s))` in `U ⊕ V` for an embedding `a` in
  `V`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint

namespace TopComb

variable {G : Type*} [Group G]

/-- The complex permutation representation `ℂ^S` of a `G`-set `S`: the functions `f : S → ℂ` with
`(g f)(s) = f(g⁻¹ s)`. -/
def SetRep (S : Type*) : Type _ := S → ℂ

namespace SetRep

variable {S : Type*} [MulAction G S] [Finite S]

/-- A finite set as a finite type. -/
@[implicit_reducible]
def fintype (S : Type*) [Finite S] : Fintype S := Fintype.ofFinite S

attribute [local instance] SetRep.fintype

instance : NormedAddCommGroup (SetRep S) := inferInstanceAs (NormedAddCommGroup (S → ℂ))

instance : NormedSpace ℂ (SetRep S) := inferInstanceAs (NormedSpace ℂ (S → ℂ))

instance : FiniteDimensional ℂ (SetRep S) := inferInstanceAs (FiniteDimensional ℂ (S → ℂ))

instance : DistribMulAction G (SetRep S) where
  smul g f := fun s ↦ f (g⁻¹ • s)
  one_smul f := funext fun s ↦ congrArg f (by rw [inv_one, one_smul])
  mul_smul g g' f := funext fun s ↦ congrArg f (by rw [mul_inv_rev, mul_smul])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem smul_apply (g : G) (f : SetRep S) (s : S) : (g • f) s = f (g⁻¹ • s) := rfl

instance : SMulCommClass G ℂ (SetRep S) := ⟨fun _ _ _ ↦ rfl⟩

theorem norm_smul (g : G) (f : SetRep S) : ‖g • f‖ = ‖f‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s ↦ norm_le_pi_norm f _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s ↦ ?_)
  have h := norm_le_pi_norm (g • f) (g • s)
  rwa [smul_apply, inv_smul_smul] at h

open Classical in
/-- The characteristic function of the point `s` of `S`. -/
def single (s : S) : SetRep S := fun t ↦ if t = s then 1 else 0

omit [Finite S] in
theorem single_self (s : S) : single s s = 1 := ite_eq_left rfl

omit [Finite S] in
theorem single_of_ne {s t : S} (h : t ≠ s) : single s t = 0 := ite_eq_right h

theorem single_smul (g : G) (s : S) : single (g • s) = g • single s := by
  funext t
  rw [smul_apply]
  by_cases h : t = g • s
  · rw [h, single_self, inv_smul_smul, single_self]
  · rw [single_of_ne h, single_of_ne fun h' ↦ h (inv_smul_eq_iff.1 h')]

theorem norm_single_le (s : S) : ‖single s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun t ↦ ?_
  by_cases h : t = s
  · rw [h, single_self, norm_one]
  · rw [single_of_ne h, norm_zero]
    exact zero_le_one

theorem one_le_norm_single_sub {s t : S} (h : s ≠ t) : 1 ≤ ‖single s - single t‖ := by
  refine le_trans ?_ (norm_le_pi_norm (single s - single t) s)
  change 1 ≤ ‖single s s - single t s‖
  rw [single_self, single_of_ne h, sub_zero, norm_one]

end SetRep

variable (G) in
/-- **The embedding of a finite `G`-set** `S` in the permutation representation `ℂ^S`, with balls of
radius `1/3`. -/
def setPoints (S : Type*) [MulAction G S] [Finite S] : SeparatedPoints G S (SetRep S) where
  point := SetRep.single
  radius := 1 / 3
  point_smul := SetRep.single_smul
  norm_point_le := SetRep.norm_single_le
  radius_pos := by norm_num
  radius_le := by norm_num
  separated _ _ h :=
    (by norm_num : (2 : ℝ) * (1 / 3) < 1).trans_le (SetRep.one_le_norm_single_sub h)
  norm_smul := SetRep.norm_smul

/-- The embedding `s ↦ (0, a(s))` of `S` in `U ⊕ V` for an embedding `a` of `S` in `V` and a
representation `U` with invariant norm. -/
def SeparatedPoints.inr {S U V : Type*} [MulAction G S] [NormedAddCommGroup U]
    [DistribMulAction G U] [NormedAddCommGroup V] [DistribMulAction G V]
    (hU : ∀ (g : G) (u : U), ‖g • u‖ = ‖u‖) (a : SeparatedPoints G S V) :
    SeparatedPoints G S (U × V) where
  point s := (0, a.point s)
  radius := a.radius
  point_smul g s := Prod.ext (smul_zero g).symm (a.point_smul g s)
  norm_point_le s := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact a.norm_point_le s
  radius_pos := a.radius_pos
  radius_le := a.radius_le
  separated s t h := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact a.separated s t h
  norm_smul g v := by
    rw [Prod.norm_def, Prod.norm_def, Prod.smul_fst, Prod.smul_snd, hU, a.norm_smul]

end TopComb
