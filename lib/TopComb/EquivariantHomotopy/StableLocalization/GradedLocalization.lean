module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Localization of graded groups at a class of homogeneous operators

Let `M_a`, `a ∈ A`, be abelian groups and let a commutative monoid `N` act on `⨁ M_a` by additive
operators, such that `n ∈ N` raises the degree by `deg n` (`TopComb.GradedMonoidAction`). The direct
sum is then a module over the monoid ring `ℤ[N]`, and for a submonoid `S` of `N` there is the
localized module `S⁻¹M` (`TopComb.GradedMonoidAction.Localized`), whose elements are the fractions
`x / s` with `s ∈ S`. A fraction `x / s` has degree `a` if `x` has degree `a + deg s`. The fractions
of degree `a` form the group `(S⁻¹M)_a` (`TopComb.GradedMonoidAction.piece`).

* `TopComb.GradedMonoidAction.isInternal_piece`: `S⁻¹M` is the direct sum of the groups `(S⁻¹M)_a`.
* `TopComb.GradedMonoidAction.bijective_localizedMap`: a homomorphism `f` induces an isomorphism of
  the localizations if there is a homomorphism `g` in the other direction and an `s ∈ S` such that
  both composites are multiplication by `s`.
* `TopComb.GradedMonoidAction.directLimitEquiv`: let `v₀, v₁, …` be a sequence in `S` with
  `vᵢ₊₁ = vᵢ + wᵢ`, such that each element of `S` is a summand of some `vᵢ`. If `N` is cancellative,
  then `(S⁻¹M)_a` is the direct limit of the groups `M_{a + deg vᵢ}` and the operators `wᵢ`.

For the Euler classes of a stable equivariant theory this is the localization described in T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 190 and p. 194–195.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

namespace TopComb

variable {N : Type*} [AddCommMonoid N] {A : Type*} [AddCommGroup A] [DecidableEq A]

variable (N) in
/-- An action of a commutative monoid `N` on the direct sum of the groups `M_a`, `a ∈ A`, by
additive operators, such that `n ∈ N` maps elements of degree `a` to elements of degree
`a + deg n`. -/
structure GradedMonoidAction (M : A → Type*) [∀ a, AddCommGroup (M a)] where
  /-- The degree of an operator. -/
  deg : N →+ A
  /-- The operators. -/
  act : Multiplicative N →* AddMonoid.End (⨁ a, M a)
  homogeneous : ∀ n a x, ∃ y : M (a + deg n), act (.ofAdd n) (.of M a x) = .of M _ y

namespace GradedMonoidAction

variable {M : A → Type*} [∀ a, AddCommGroup (M a)] (α : GradedMonoidAction N M)

/-- The operator of `n ∈ N` on `⨁ M_a`. -/
def op (n : N) : (⨁ a, M a) →+ ⨁ a, M a := α.act (.ofAdd n)

theorem op_zero (x) : α.op 0 x = x := by
  rw [op, ofAdd_zero, map_one]
  rfl

theorem op_add (m n : N) (x) : α.op (m + n) x = α.op m (α.op n x) := by
  rw [op, ofAdd_add, map_mul]
  rfl

theorem op_comm (m n : N) (x) : α.op m (α.op n x) = α.op n (α.op m x) := by
  rw [← op_add, add_comm, op_add]

theorem exists_op_of (n : N) {a b : A} (h : b = a + α.deg n) (x : M a) :
    ∃ y : M b, α.op n (.of M a x) = .of M b y := by
  subst h
  exact α.homogeneous n a x

/-- The component of `n x` in degree `a + deg n` is given by the component of `x` in degree `a`. -/
theorem of_op_apply (n : N) (x : ⨁ a, M a) (a : A) :
    .of M _ (α.op n x (a + α.deg n)) = α.op n (.of M a (x a)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of c x =>
    by_cases hc : c = a
    · subst hc
      obtain ⟨y, hy⟩ := α.exists_op_of n rfl x
      rw [DirectSum.of_eq_same, hy, DirectSum.of_eq_same]
    · obtain ⟨y, hy⟩ := α.exists_op_of n rfl x
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hc), hy, DirectSum.of_eq_of_ne _ _ _
        fun h ↦ hc (add_right_cancel h).symm, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, map_add,
      map_add, hx, hy]

theorem op_of_apply_eq_zero {n : N} {x : ⨁ a, M a} (h : α.op n x = 0) (a : A) :
    α.op n (.of M a (x a)) = 0 := by
  rw [← α.of_op_apply, h, DirectSum.zero_apply, map_zero]

/-! ### The localization -/

/-- The direct sum `⨁ M_a` as a module over the monoid ring `ℤ[N]`. -/
def Total (_ : GradedMonoidAction N M) : Type _ := ⨁ a, M a

instance : AddCommGroup α.Total := inferInstanceAs (AddCommGroup (⨁ a, M a))

instance : Module (AddMonoidAlgebra ℤ N) α.Total :=
  letI : Module (AddMonoid.End (⨁ a, M a)) α.Total :=
    inferInstanceAs (Module (AddMonoid.End (⨁ a, M a)) (⨁ a, M a))
  Module.compHom _ (AddMonoidAlgebra.lift ℤ (AddMonoid.End (⨁ a, M a)) N α.act).toRingHom

theorem of_smul (n : N) (x : α.Total) :
    AddMonoidAlgebra.of ℤ N (.ofAdd n) • x = α.op n x := by
  change AddMonoidAlgebra.lift ℤ (AddMonoid.End (⨁ a, M a)) N α.act
    (AddMonoidAlgebra.of ℤ N (.ofAdd n)) x = _
  rw [AddMonoidAlgebra.lift_of]
  rfl

variable (S : AddSubmonoid N)

/-- The multiplicatively closed subset of `ℤ[N]` given by a submonoid `S` of `N`. -/
def denominators : Submonoid (AddMonoidAlgebra ℤ N) :=
  S.toSubmonoid.map (AddMonoidAlgebra.of ℤ N)

variable {S} in
/-- The element of `ℤ[N]` given by an element of `S`. -/
def denominator (s : S) : denominators S :=
  ⟨AddMonoidAlgebra.of ℤ N (.ofAdd (s : N)), ⟨.ofAdd (s : N), s.2, rfl⟩⟩

variable {S} in
theorem denominator_add (s t : S) : denominator (s + t) = denominator s * denominator t :=
  Subtype.ext (map_mul (AddMonoidAlgebra.of ℤ N) _ _)

variable {S} in
theorem exists_denominator_eq (d : denominators S) : ∃ s : S, denominator s = d := by
  obtain ⟨-, n, hn, rfl⟩ := d
  exact ⟨⟨n.toAdd, hn⟩, rfl⟩

variable {S} in
theorem denominator_smul (s : S) (x : α.Total) : denominator s • x = α.op (s : N) x :=
  α.of_smul s x

/-- **The localization `S⁻¹M`** of the graded group `M` at a submonoid `S` of the monoid `N` of
operators: the localized module of `⨁ M_a` over the monoid ring `ℤ[N]`. -/
abbrev Localized : Type _ := LocalizedModule (denominators S) α.Total

variable {S}

/-- The fraction `x / s`. -/
def frac (x : ⨁ a, M a) (s : S) : α.Localized S :=
  LocalizedModule.mk (M := α.Total) x (denominator s)

theorem exists_frac (z : α.Localized S) : ∃ x s, α.frac x s = z := by
  induction z using LocalizedModule.induction_on with
  | h x d =>
    obtain ⟨s, rfl⟩ := exists_denominator_eq d
    exact ⟨x, s, rfl⟩

/-- Two fractions `x / s` and `y / t` are equal if and only if `u t x = u s y` for some `u ∈ S`
(T. tom Dieck, *Transformation Groups*, p. 190). -/
theorem frac_eq_frac_iff {x y : ⨁ a, M a} {s t : S} :
    α.frac x s = α.frac y t ↔ ∃ u : S, α.op u (α.op t x) = α.op u (α.op s y) := by
  have key : ∀ (u s : S) (x : α.Total), denominator u • denominator s • x = α.op u (α.op s x) :=
    fun u s x ↦ (α.denominator_smul u _).trans (congrArg (α.op u) (α.denominator_smul s x))
  refine (LocalizedModule.mk_eq (M := α.Total)).trans ?_
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨u, rfl⟩ := exists_denominator_eq d
    exact ⟨u, (key u t x).symm.trans (hd.trans (key u s y))⟩
  · rintro ⟨u, hu⟩
    exact ⟨denominator u, (key u t x).trans (hu.trans (key u s y).symm)⟩

theorem frac_eq_zero_iff {x : ⨁ a, M a} {s : S} :
    α.frac x s = 0 ↔ ∃ u : S, α.op (u : N) x = 0 := by
  have h : (0 : α.Localized S) = α.frac 0 s := (LocalizedModule.zero_mk _).symm
  rw [h, frac_eq_frac_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u + s, ?_⟩
    rw [AddSubmonoid.coe_add, op_add, hu, map_zero, map_zero]
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [op_comm, hu, map_zero, map_zero]

theorem frac_zero (s : S) : α.frac 0 s = 0 := LocalizedModule.zero_mk _

theorem frac_add_frac (x y : ⨁ a, M a) (s t : S) :
    α.frac x s + α.frac y t = α.frac (α.op t x + α.op s y) (s + t) := by
  refine (LocalizedModule.mk_add_mk (M := α.Total)).trans ?_
  rw [← denominator_add]
  exact congrArg (fun z : α.Total ↦ LocalizedModule.mk z (denominator (s + t)))
    (congrArg₂ (fun z z' : α.Total ↦ z + z') (α.denominator_smul t x) (α.denominator_smul s y))

theorem frac_neg (x : ⨁ a, M a) (s : S) : α.frac (-x) s = -α.frac x s := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [frac_add_frac, map_neg, neg_add_cancel, frac_zero]

theorem frac_add (x y : ⨁ a, M a) (s : S) : α.frac (x + y) s = α.frac x s + α.frac y s := by
  rw [frac_add_frac, frac_eq_frac_iff]
  refine ⟨0, ?_⟩
  rw [AddSubmonoid.coe_add, op_add, map_add (α.op (s : N)) x y, map_add (α.op (s : N))]

/-- Expansion of a fraction. -/
theorem frac_op (x : ⨁ a, M a) (s t : S) {n : N} (h : (t : N) = s + n) :
    α.frac (α.op n x) t = α.frac x s := by
  rw [frac_eq_frac_iff]
  refine ⟨0, ?_⟩
  rw [h, op_add]

/-! ### The grading -/

variable (S) in
/-- **The group `(S⁻¹M)_a` of the fractions of degree `a`**: the fractions `x / s`, where `x` has
degree `a + deg s` (T. tom Dieck, *Transformation Groups*, p. 190). -/
def piece (a : A) : AddSubgroup (α.Localized S) where
  carrier := {z | ∃ (s : S) (x : M (a + α.deg s)), α.frac (.of M _ x) s = z}
  zero_mem' := ⟨0, 0, by rw [map_zero, frac_zero]⟩
  add_mem' := by
    rintro _ _ ⟨s, x, rfl⟩ ⟨t, y, rfl⟩
    obtain ⟨x', hx⟩ := α.exists_op_of (t : N) (b := a + α.deg ((s + t : S) : N))
      (by rw [AddSubmonoid.coe_add, map_add, add_assoc]) x
    obtain ⟨y', hy⟩ := α.exists_op_of (s : N) (b := a + α.deg ((s + t : S) : N))
      (by rw [AddSubmonoid.coe_add, map_add, add_assoc, add_comm (α.deg _)]) y
    exact ⟨s + t, x' + y', by rw [frac_add_frac, hx, hy, map_add]⟩
  neg_mem' := by
    rintro _ ⟨s, x, rfl⟩
    exact ⟨s, -x, by rw [map_neg, frac_neg]⟩

theorem mem_piece {a : A} {z : α.Localized S} :
    z ∈ α.piece S a ↔ ∃ (s : S) (x : M (a + α.deg s)), α.frac (.of M _ x) s = z := Iff.rfl

theorem frac_of_mem_piece {a b : A} (s : S) (h : b = a + α.deg s) (x : M b) :
    α.frac (.of M b x) s ∈ α.piece S a := by
  subst h
  exact ⟨s, x, rfl⟩

/-- **The localization is graded**: `S⁻¹M` is the direct sum of the groups `(S⁻¹M)_a`. -/
theorem isInternal_piece : DirectSum.IsInternal (α.piece S) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    -- a common denominator of all components
    have key : ∀ z : ⨁ a, α.piece S a, ∃ (s : S) (x : ⨁ a, M a),
        DirectSum.coeAddMonoidHom (α.piece S) z = α.frac x s ∧
          ∀ a, (z a : α.Localized S) = α.frac (.of M _ (x (a + α.deg s))) s := by
      intro z
      induction z using DirectSum.induction_on with
      | zero => exact ⟨0, 0, by simp [frac_zero], fun a ↦ by simp [frac_zero]⟩
      | of b z =>
        obtain ⟨_, s, x, rfl⟩ := z
        refine ⟨s, .of M _ x, DirectSum.coeAddMonoidHom_of _ _ _, fun a ↦ ?_⟩
        by_cases hab : a = b
        · subst hab
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ hab, DirectSum.of_eq_of_ne _ _ _
            fun h ↦ hab (add_right_cancel h), map_zero, frac_zero]
          rfl
      | add z z' h h' =>
        obtain ⟨s, x, h1, h2⟩ := h
        obtain ⟨t, y, h3, h4⟩ := h'
        refine ⟨s + t, α.op t x + α.op s y, by rw [map_add, h1, h3, frac_add_frac], fun a ↦ ?_⟩
        rw [DirectSum.add_apply, AddSubgroup.coe_add, h2, h4, frac_add_frac]
        refine congrArg (fun x ↦ α.frac x (s + t)) ?_
        rw [← of_op_apply, ← of_op_apply, DirectSum.add_apply, map_add,
          show a + α.deg s + α.deg t = a + α.deg ((s + t : S) : N) by
            rw [AddSubmonoid.coe_add, map_add, add_assoc],
          show a + α.deg t + α.deg s = a + α.deg ((s + t : S) : N) by
            rw [AddSubmonoid.coe_add, map_add, add_assoc, add_comm (α.deg _)]]
    obtain ⟨s, x, h1, h2⟩ := key z
    rw [h1, frac_eq_zero_iff] at hz
    obtain ⟨u, hu⟩ := hz
    refine DFinsupp.ext fun a ↦ Subtype.ext ?_
    refine (h2 a).trans ((α.frac_eq_zero_iff).2 ⟨u, α.op_of_apply_eq_zero hu _⟩)
  · intro z
    obtain ⟨x, s, rfl⟩ := α.exists_frac z
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero, frac_zero]⟩
    | of a x => exact ⟨.of (fun a ↦ α.piece S a) (a - α.deg s) ⟨_, α.frac_of_mem_piece s
        (sub_add_cancel _ _).symm x⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩
    | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨z', hz'⟩ := hy
      exact ⟨z + z', by rw [map_add, hz, hz', frac_add]⟩

/-! ### Homomorphisms -/

section Hom

variable {M' : A → Type*} [∀ a, AddCommGroup (M' a)] (β : GradedMonoidAction N M')

/-- A homomorphism which commutes with the operators, as a homomorphism of modules over `ℤ[N]`. -/
def totalMap (f : (⨁ a, M a) →+ ⨁ a, M' a) (hf : ∀ n x, f (α.op n x) = β.op n (f x)) :
    α.Total →ₗ[AddMonoidAlgebra ℤ N] β.Total where
  toFun := f
  map_add' := map_add f
  map_smul' r x := by
    let F : α.Total →+ β.Total := f
    change F (r • x) = r • F x
    induction r using AddMonoidAlgebra.induction_on with
    | of n => exact (congrArg f (α.of_smul n x)).trans ((hf n x).trans (β.of_smul n _).symm)
    | add r r' h h' => rw [add_smul, add_smul, ← h, ← h', map_add]
    | smul n r h => rw [smul_assoc, smul_assoc, ← h, map_zsmul]

variable (S) in
/-- The homomorphism `S⁻¹M → S⁻¹M'`, `x / s ↦ f(x) / s`, of a homomorphism `f` which commutes with
the operators. -/
def localizedMap (f : (⨁ a, M a) →+ ⨁ a, M' a) (hf : ∀ n x, f (α.op n x) = β.op n (f x)) :
    α.Localized S →ₗ[AddMonoidAlgebra ℤ N] β.Localized S :=
  IsLocalizedModule.map (denominators S) (LocalizedModule.mkLinearMap _ α.Total)
    (LocalizedModule.mkLinearMap _ β.Total) (α.totalMap β f hf)

variable {β}

theorem localizedMap_frac (f : (⨁ a, M a) →+ ⨁ a, M' a)
    (hf : ∀ n x, f (α.op n x) = β.op n (f x)) (x) (s : S) :
    α.localizedMap S β f hf (α.frac x s) = β.frac (f x) s :=
  IsLocalizedModule.map_LocalizedModules _ (α.totalMap β f hf) x (denominator s)

/-- If `f` preserves the degrees, then so does the induced homomorphism of the localizations. -/
theorem localizedMap_mem_piece (f : (⨁ a, M a) →+ ⨁ a, M' a)
    (hf : ∀ n x, f (α.op n x) = β.op n (f x)) (hdeg : α.deg = β.deg)
    (hhom : ∀ a x, ∃ y, f (.of M a x) = .of M' a y) {a : A} {z} (hz : z ∈ α.piece S a) :
    α.localizedMap S β f hf z ∈ β.piece S a := by
  obtain ⟨s, x, rfl⟩ := hz
  obtain ⟨y, hy⟩ := hhom _ x
  rw [localizedMap_frac, hy]
  exact β.frac_of_mem_piece s (by rw [hdeg]) y

variable (S) in
/-- The homomorphisms `(S⁻¹M)_a → (S⁻¹M')_a` given by a homomorphism `f` which preserves the
degrees. -/
def pieceMap (f : (⨁ a, M a) →+ ⨁ a, M' a) (hf : ∀ n x, f (α.op n x) = β.op n (f x))
    (hdeg : α.deg = β.deg) (hhom : ∀ a x, ∃ y, f (.of M a x) = .of M' a y) (a : A) :
    α.piece S a →+ β.piece S a where
  toFun y := ⟨_, α.localizedMap_mem_piece f hf hdeg hhom y.2⟩
  map_zero' := Subtype.ext (map_zero (α.localizedMap S β f hf))
  map_add' y y' := Subtype.ext (map_add (α.localizedMap S β f hf) y.1 y'.1)

/-- **Surjectivity in each degree.** If `f` preserves the degrees and the induced homomorphism
`S⁻¹M → S⁻¹M'` is surjective, then so are the homomorphisms `(S⁻¹M)_a → (S⁻¹M')_a`. -/
theorem exists_mem_piece_localizedMap_eq (f : (⨁ a, M a) →+ ⨁ a, M' a)
    (hf : ∀ n x, f (α.op n x) = β.op n (f x)) (hdeg : α.deg = β.deg)
    (hhom : ∀ a x, ∃ y, f (.of M a x) = .of M' a y)
    (h : Function.Surjective (α.localizedMap S β f hf)) {a : A} {z} (hz : z ∈ β.piece S a) :
    ∃ y ∈ α.piece S a, α.localizedMap S β f hf y = z := by
  let F : ∀ a, α.piece S a →+ β.piece S a := α.pieceMap S f hf hdeg hhom
  have hF : ∀ w, DirectSum.coeAddMonoidHom (β.piece S) (DirectSum.map F w) =
      α.localizedMap S β f hf (DirectSum.coeAddMonoidHom (α.piece S) w) := fun w ↦
    DFunLike.congr_fun (DirectSum.addHom_ext
      (f := (DirectSum.coeAddMonoidHom (β.piece S)).comp (DirectSum.map F))
      (g := (α.localizedMap S β f hf).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (α.piece S)))
      fun a y ↦ by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DirectSum.map_of,
          DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl) w
  obtain ⟨y, hy⟩ := h z
  obtain ⟨w, rfl⟩ := α.isInternal_piece.2 y
  refine ⟨w a, (w a).2, ?_⟩
  have h1 : DirectSum.map F w = .of (fun a ↦ β.piece S a) a ⟨z, hz⟩ :=
    β.isInternal_piece.1 (by rw [hF, hy, DirectSum.coeAddMonoidHom_of])
  have h2 : F a (w a) = ⟨z, hz⟩ := by
    rw [← DirectSum.map_apply, h1, DirectSum.of_eq_same]
  exact congrArg Subtype.val h2

variable (S) in
/-- **The isomorphisms `(S⁻¹M)_a ≅ (S⁻¹M')_a`** given by a homomorphism `f` which preserves the
degrees and induces an isomorphism of the localizations. -/
def pieceEquiv (f : (⨁ a, M a) →+ ⨁ a, M' a) (hf : ∀ n x, f (α.op n x) = β.op n (f x))
    (hdeg : α.deg = β.deg) (hhom : ∀ a x, ∃ y, f (.of M a x) = .of M' a y)
    (h : Function.Bijective (α.localizedMap S β f hf)) (a : A) : α.piece S a ≃+ β.piece S a :=
  AddEquiv.ofBijective (α.pieceMap S f hf hdeg hhom a)
    ⟨fun _ _ hyy' ↦ Subtype.ext (h.1 (congrArg Subtype.val hyy')), fun z ↦ by
      obtain ⟨y, hy, hyz⟩ := α.exists_mem_piece_localizedMap_eq f hf hdeg hhom h.2 z.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩

theorem coe_pieceEquiv (f : (⨁ a, M a) →+ ⨁ a, M' a) (hf : ∀ n x, f (α.op n x) = β.op n (f x))
    (hdeg : α.deg = β.deg) (hhom : ∀ a x, ∃ y, f (.of M a x) = .of M' a y)
    (h : Function.Bijective (α.localizedMap S β f hf)) (a : A) (y : α.piece S a) :
    (α.pieceEquiv S f hf hdeg hhom h a y : β.Localized S) = α.localizedMap S β f hf y := rfl

/-- **A criterion for local isomorphisms.** Let `f` commute with the operators, and assume that
there are `s ∈ S` and a homomorphism `g` in the other direction such that `g f` and `f g` are the
operators of `s`. Then `f` induces an isomorphism of the localizations. -/
theorem bijective_localizedMap (f : (⨁ a, M a) →+ ⨁ a, M' a)
    (hf : ∀ n x, f (α.op n x) = β.op n (f x)) (s : S) (g : (⨁ a, M' a) →+ ⨁ a, M a)
    (hgf : ∀ x, g (f x) = α.op s x) (hfg : ∀ y, f (g y) = β.op s y) :
    Function.Bijective (α.localizedMap S β f hf) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, t, rfl⟩ := α.exists_frac z
    rw [localizedMap_frac, frac_eq_zero_iff] at hz
    obtain ⟨u, hu⟩ := hz
    refine (α.frac_eq_zero_iff).2 ⟨s + u, ?_⟩
    rw [AddSubmonoid.coe_add, op_add, ← hgf, hf, hu, map_zero]
  · intro z
    obtain ⟨y, t, rfl⟩ := β.exists_frac z
    refine ⟨α.frac (g y) (t + s), ?_⟩
    rw [localizedMap_frac, hfg]
    exact β.frac_op y t (t + s) rfl

end Hom

/-! ### The localization as a direct limit -/

section DirectLimit

variable (v w : ℕ → N) (a : A)

/-- The sum `wᵢ + ⋯ + wⱼ₋₁`. -/
def step (i j : ℕ) : N := ∑ k ∈ Finset.Ico i j, w k

variable {v w}

theorem add_step (hvw : ∀ i, v (i + 1) = v i + w i) {i j : ℕ} (h : i ≤ j) :
    v i + step w i j = v j := by
  induction j, h using Nat.le_induction with
  | base => rw [step, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ j h ih => rw [step, Finset.sum_Ico_succ_top h, ← add_assoc, ← step, ih, hvw]

variable (hvw : ∀ i, v (i + 1) = v i + w i)

/-- The homomorphism `M_{a + deg vᵢ} → M_{a + deg vⱼ}`, for `i ≤ j`, given by the operator of
`wᵢ + ⋯ + wⱼ₋₁`. -/
def transition (_ : ∀ i, v (i + 1) = v i + w i) (i j : ℕ) (_ : i ≤ j) :
    M (a + α.deg (v i)) →+ M (a + α.deg (v j)) where
  toFun x := α.op (step w i j) (.of M _ x) (a + α.deg (v j))
  map_zero' := by rw [map_zero, map_zero, DirectSum.zero_apply]
  map_add' x y := by rw [map_add, map_add, DirectSum.add_apply]

theorem of_transition {i j : ℕ} (h : i ≤ j) (x : M (a + α.deg (v i))) :
    .of M _ (α.transition a hvw i j h x) = α.op (step w i j) (.of M _ x) := by
  obtain ⟨y, hy⟩ := α.exists_op_of (step w i j) (b := a + α.deg (v j))
    (by rw [← add_step hvw h, map_add, add_assoc]) x
  have h1 : α.transition a hvw i j h x = α.op (step w i j) (.of M _ x) (a + α.deg (v j)) := rfl
  rw [h1, hy, DirectSum.of_eq_same]

instance directedSystem_transition :
    DirectedSystem (fun i ↦ M (a + α.deg (v i))) fun i j h ↦ α.transition a hvw i j h where
  map_self i x := by
    refine DirectSum.of_injective (β := M) _ ?_
    rw [of_transition, step, Finset.Ico_self, Finset.sum_empty, op_zero]
  map_map i j k hij hjk x := by
    refine DirectSum.of_injective (β := M) _ ?_
    rw [of_transition, of_transition, of_transition, ← op_add, add_comm, step, step, step,
      Finset.sum_Ico_consecutive _ hij hjk]

/-- The homomorphism `M_{a + deg s} → (S⁻¹M)_a`, `x ↦ x / s`. -/
def fracHom (s : S) : M (a + α.deg s) →+ α.piece S a where
  toFun x := ⟨α.frac (.of M _ x) s, α.frac_of_mem_piece s rfl x⟩
  map_zero' := Subtype.ext (by
    change α.frac (.of M _ 0) s = 0
    rw [map_zero, frac_zero])
  map_add' x y := Subtype.ext (by
    change α.frac (.of M _ (x + y)) s = α.frac _ s + α.frac _ s
    rw [map_add, frac_add])

theorem fracHom_transition (hv : ∀ i, v i ∈ S) (i j : ℕ) (h : i ≤ j) (x : M (a + α.deg (v i))) :
    α.fracHom a ⟨v j, hv j⟩ (α.transition a hvw i j h x) = α.fracHom a ⟨v i, hv i⟩ x :=
  Subtype.ext (by
    change α.frac (.of M _ (α.transition a hvw i j h x)) _ = α.frac _ _
    rw [of_transition]
    exact α.frac_op _ _ _ (add_step hvw h).symm)

/-- **The localization in degree `a` as a direct limit** (T. tom Dieck, *Transformation Groups*,
p. 195). Let `v₀, v₁, …` be a sequence in `S` with `vᵢ₊₁ = vᵢ + wᵢ`, such that for each `s ∈ S`
there are `i` and `r ∈ N` with `vᵢ = s + r`. If `N` is cancellative, then `(S⁻¹M)_a` is the direct
limit of the groups `M_{a + deg vᵢ}` with the operators of `wᵢ`. The class of `x ∈ M_{a + deg vᵢ}`
is `x / vᵢ`. -/
def directLimitEquiv [IsCancelAdd N] (hv : ∀ i, v i ∈ S) (hcof : ∀ s ∈ S, ∃ i r, v i = s + r) :
    AddCommGroup.DirectLimit (fun i ↦ M (a + α.deg (v i))) (α.transition a hvw) ≃+ α.piece S a :=
  AddEquiv.ofBijective
    (AddCommGroup.DirectLimit.lift (fun i ↦ M (a + α.deg (v i))) (α.transition a hvw) (α.piece S a)
      (fun i ↦ α.fracHom a ⟨v i, hv i⟩) (α.fracHom_transition a hvw hv)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using AddCommGroup.DirectLimit.induction_on with
      | ih i x =>
        rw [AddCommGroup.DirectLimit.lift_of] at hz
        obtain ⟨u, hu⟩ := (α.frac_eq_zero_iff).1 (congrArg Subtype.val hz)
        obtain ⟨j, r, hj⟩ := hcof (u + v i) (S.add_mem u.2 (hv i))
        have hj' : step w i (max i j) = r + step w j (max i j) + u := by
          refine add_left_cancel (a := v i) ?_
          rw [add_step hvw (le_max_left i j), ← add_step hvw (le_max_right i j), hj]
          abel
        rw [← AddCommGroup.DirectLimit.of_f (hij := le_max_left i j)]
        have h0 : α.transition a hvw i (max i j) (le_max_left i j) x = 0 := by
          refine DirectSum.of_injective (β := M) _ ?_
          rw [of_transition, hj', op_add, hu, map_zero, map_zero]
        rw [h0, map_zero]
    · rintro ⟨_, s, x, rfl⟩
      obtain ⟨i, r, hi⟩ := hcof s s.2
      obtain ⟨y, hy⟩ := α.exists_op_of r (b := a + α.deg (v i))
        (by rw [hi, map_add, add_assoc]) x
      refine ⟨AddCommGroup.DirectLimit.of _ _ i y, ?_⟩
      rw [AddCommGroup.DirectLimit.lift_of]
      refine Subtype.ext ?_
      change α.frac (.of M _ y) _ = _
      rw [← hy]
      exact α.frac_op _ _ _ hi)

theorem directLimitEquiv_of [IsCancelAdd N] (hv : ∀ i, v i ∈ S)
    (hcof : ∀ s ∈ S, ∃ i r, v i = s + r) (i : ℕ) (x : M (a + α.deg (v i))) :
    (α.directLimitEquiv a hvw hv hcof (AddCommGroup.DirectLimit.of _ _ i x) : α.Localized S) =
      α.frac (.of M _ x) ⟨v i, hv i⟩ := by
  refine congrArg Subtype.val (?_ : _ = α.fracHom a ⟨v i, hv i⟩ x)
  exact AddCommGroup.DirectLimit.lift_of (G := fun i ↦ M (a + α.deg (v i))) _ _
    (α.fracHom_transition a hvw hv) i x

end DirectLimit

end GradedMonoidAction

end TopComb
