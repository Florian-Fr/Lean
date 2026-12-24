module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Abelian groups whose characters lift to the rational numbers

Let `M` be an abelian group. A character `χ : M → ℚ/ℤ` lifts to `ℚ` if it is the composition of a
homomorphism `M → ℚ` with the projection. The obstruction is a class in `Ext(M, ℤ)`.

* `TopComb.RationalCharacters.eq_zero_of_hom_int`: every homomorphism from the character group
  `Hom(M, ℚ/ℤ)` to `ℤ` is zero. Therefore `Ext(M, ℤ)`, a quotient of `Hom(M, ℚ/ℤ)`, is not
  isomorphic to `ℤ`;
* `TopComb.RationalCharacters.subsingleton_of_lifts`: if all characters of `M` lift to `ℚ` and
  `Hom(M, ℤ) = 0`, then `M = 0`;
* `TopComb.RationalCharacters.nonempty_equiv_int`: if all characters of `M` lift to `ℚ` and
  `Hom(M, ℤ) ≅ ℤ`, then `M ≅ ℤ`.

The group `M` is not assumed to be finitely generated.
-/

@[expose] public section

namespace TopComb.RationalCharacters

/-- The group `ℚ/ℤ`. -/
abbrev RatCircle := AddCircle (1 : ℚ)

variable {M : Type*} [AddCommGroup M]

theorem coe_eq_zero_iff_int (q : ℚ) : (q : RatCircle) = 0 ↔ ∃ k : ℤ, (k : ℚ) = q := by
  rw [AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k ↦ by rw [zsmul_eq_mul, mul_one]

/-- A character of `M` lifts to `ℚ`. -/
def Lifts (χ : M →+ RatCircle) : Prop := ∃ ψ : M →+ ℚ, ∀ x, (ψ x : RatCircle) = χ x

/-! ### Homomorphisms from the character group to the integers -/

theorem int_eq_zero_of_forall_pow_dvd {r : ℕ} (hr : 2 ≤ r) {a : ℤ}
    (h : ∀ k : ℕ, (r : ℤ) ^ k ∣ a) : a = 0 := by
  by_contra ha
  have h₁ := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 (h a.natAbs))
  have h₂ : a.natAbs < r ^ a.natAbs := Nat.lt_pow_self hr
  rw [Int.abs_eq_natAbs] at h₁
  exact absurd (by exact_mod_cast h₁) h₂.not_ge

/-- If the multiplication by some `r ≥ 2` is bijective on `P`, then every homomorphism
`Hom(M, P) → ℤ` is zero. -/
theorem hom_int_eq_zero_of_bijective {P : Type*} [AddCommGroup P] {r : ℕ} (hr : 2 ≤ r)
    (h : Function.Bijective fun x : P ↦ r • x) (θ : (M →+ P) →+ ℤ) (ρ : M →+ P) : θ ρ = 0 := by
  let u : P ≃+ P := AddEquiv.ofBijective (nsmulAddMonoidHom r) h
  have hu (ρ : M →+ P) : r • (u.symm.toAddMonoidHom.comp ρ) = ρ :=
    AddMonoidHom.ext fun x ↦ u.apply_symm_apply (ρ x)
  refine int_eq_zero_of_forall_pow_dvd hr fun k ↦ ?_
  induction k generalizing ρ with
  | zero => exact one_dvd _
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (u.symm.toAddMonoidHom.comp ρ)
    refine ⟨c, ?_⟩
    rw [← hu ρ, map_nsmul, hc, nsmul_eq_mul]
    ring

/-- The elements of `ℚ/ℤ` whose order divides an element of a multiplicative set of integers. -/
def torsionPart (S : Submonoid ℕ) : AddSubgroup RatCircle where
  carrier := {x | ∃ m ∈ S, m • x = 0}
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, S.mul_mem hm hn, ?_⟩
    rw [smul_add, mul_comm, mul_smul, hx, smul_zero, mul_comm, mul_smul, hy, smul_zero, add_zero]
  zero_mem' := ⟨1, S.one_mem, smul_zero _⟩
  neg_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, by rw [smul_neg, hx, neg_zero]⟩

/-- If `r` is prime to the elements of `S`, the multiplication by `r` is bijective on the part of
`ℚ/ℤ` with orders in `S`. -/
theorem bijective_torsionPart {S : Submonoid ℕ} {r : ℕ} (h : ∀ m ∈ S, r.Coprime m) :
    Function.Bijective fun x : torsionPart S ↦ r • x := by
  have key (x : torsionPart S) : ∃ a : ℤ, a • r • x = x := by
    obtain ⟨x, m, hm, hx⟩ := x
    have hb : (1 : ℤ) = r * r.gcdA m + m * r.gcdB m := by
      rw [← Nat.gcd_eq_gcd_ab, h m hm, Nat.cast_one]
    refine ⟨r.gcdA m, Subtype.ext ?_⟩
    change r.gcdA m • r • x = x
    have hx' : (m : ℤ) • x = 0 := by rw [natCast_zsmul, hx]
    calc r.gcdA m • r • x = (r * r.gcdA m : ℤ) • x := by
          rw [mul_comm, mul_smul, natCast_zsmul]
      _ = (r * r.gcdA m : ℤ) • x + r.gcdB m • (m : ℤ) • x := by rw [hx', smul_zero, add_zero]
      _ = x := by rw [smul_smul, mul_comm (r.gcdB m), ← add_smul, ← hb, one_smul]
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := key (x - y)
    have h0 : r • (x - y) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hxy
    rw [h0, smul_zero] at ha
    exact sub_eq_zero.1 ha.symm
  · intro x
    obtain ⟨a, ha⟩ := key x
    exact ⟨a • x, (smul_comm r a x).trans ha⟩

/-- The odd natural numbers. -/
def oddSubmonoid : Submonoid ℕ where
  carrier := {m | Odd m}
  mul_mem' := Odd.mul
  one_mem' := odd_one

/-- Every element of `ℚ/ℤ` has finite order. -/
theorem exists_nsmul_eq_zero (x : RatCircle) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨q.den, q.den_pos, ?_⟩
  refine (AddCircle.coe_nsmul (p := (1 : ℚ))).symm.trans ((coe_eq_zero_iff_int _).2 ⟨q.num, ?_⟩)
  rw [nsmul_eq_mul, Rat.den_mul_eq_num]

/-- The group `ℚ/ℤ` is the direct sum of the elements of order a power of two and of odd order. -/
theorem isCompl_torsionPart :
    IsCompl (AddSubgroup.toIntSubmodule (torsionPart (Submonoid.powers 2)))
      (AddSubgroup.toIntSubmodule (torsionPart oddSubmonoid)) := by
  have hc {k m : ℕ} (hm : Odd m) : (2 ^ k).Coprime m :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hm)
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨_, ⟨k, rfl⟩, hx⟩ ⟨m, hm, hy⟩
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.2 hx
    have h' := addOrderOf_dvd_iff_nsmul_eq_zero.2 hy
    have h₁ := Nat.dvd_gcd h h'
    rw [show Nat.gcd (2 ^ k) m = 1 from hc hm, Nat.dvd_one] at h₁
    exact AddMonoid.addOrderOf_eq_one_iff.1 h₁
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    obtain ⟨N, hN, hx⟩ := exists_nsmul_eq_zero x
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
    have hb : (1 : ℤ) = (2 ^ k : ℕ) * (2 ^ k).gcdA m + m * (2 ^ k).gcdB m := by
      rw [← Nat.gcd_eq_gcd_ab, hc hm, Nat.cast_one]
    refine Submodule.mem_sup.2 ⟨(m * (2 ^ k).gcdB m : ℤ) • x, ⟨2 ^ k, ⟨k, rfl⟩, ?_⟩,
      ((2 ^ k : ℕ) * (2 ^ k).gcdA m : ℤ) • x, ⟨m, hm, ?_⟩, ?_⟩
    · rw [← natCast_zsmul, smul_smul, ← mul_assoc, mul_comm, ← Nat.cast_mul, mul_smul,
        natCast_zsmul, hx, smul_zero]
    · rw [← natCast_zsmul, smul_smul, ← mul_assoc, mul_comm, ← Nat.cast_mul, mul_comm m, mul_smul,
        natCast_zsmul, hx, smul_zero]
    · rw [← add_smul, add_comm, ← hb, one_smul]

/-- **Homomorphisms from the character group to the integers.** For every abelian group `M`, every
homomorphism `Hom(M, ℚ/ℤ) → ℤ` is zero. -/
theorem eq_zero_of_hom_int (θ : (M →+ RatCircle) →+ ℤ) : θ = 0 := by
  let P := torsionPart (Submonoid.powers 2)
  let O := torsionPart oddSubmonoid
  have hP (ρ : M →+ P) : θ (P.subtype.comp ρ) = 0 :=
    hom_int_eq_zero_of_bijective (r := 3) (by norm_num) (bijective_torsionPart (by
      rintro _ ⟨k, rfl⟩
      exact Nat.Coprime.pow_right k (by decide)))
      (θ.comp (AddMonoidHom.compHom P.subtype)) ρ
  have hO (ρ : M →+ O) : θ (O.subtype.comp ρ) = 0 :=
    hom_int_eq_zero_of_bijective (r := 2) le_rfl (bijective_torsionPart fun m hm ↦
      Nat.coprime_two_left.2 hm) (θ.comp (AddMonoidHom.compHom O.subtype)) ρ
  refine AddMonoidHom.ext fun χ ↦ ?_
  let e := Submodule.prodEquivOfIsCompl _ _ isCompl_torsionPart
  let a : RatCircle →+ P := (AddMonoidHom.fst P O).comp e.symm.toLinearMap.toAddMonoidHom
  let b : RatCircle →+ O := (AddMonoidHom.snd P O).comp e.symm.toLinearMap.toAddMonoidHom
  have hχ : χ = P.subtype.comp (a.comp χ) + O.subtype.comp (b.comp χ) :=
    AddMonoidHom.ext fun x ↦ (e.apply_symm_apply (χ x)).symm
  rw [hχ, map_add, hP, hO]
  rfl

/-! ### Groups with liftable characters -/

/-- A homomorphism to `ℚ` with integral values is a homomorphism to `ℤ`. -/
theorem exists_hom_int (ψ : M →+ ℚ) (h : ∀ x, ∃ k : ℤ, (k : ℚ) = ψ x) :
    ∃ φ : M →+ ℤ, ∀ x, (φ x : ℚ) = ψ x := by
  choose f hf using h
  exact ⟨AddMonoidHom.mk' f fun x y ↦ Int.cast_injective (α := ℚ) (by
    rw [hf, Int.cast_add, hf, hf, map_add]), hf⟩

/-- A point outside a subgroup is detected by a character that is zero on the subgroup. -/
theorem exists_character (N : AddSubgroup M) {x : M} (hx : x ∉ N) :
    ∃ χ : M →+ RatCircle, (∀ y ∈ N, χ y = 0) ∧ χ x ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : M ⧸ N)) fun h ↦ hx ((QuotientAddGroup.eq_zero_iff x).1 h)
  refine ⟨AddMonoidHom.comp c (QuotientAddGroup.mk' N), fun y hy ↦ ?_, hc⟩
  exact (congrArg c ((QuotientAddGroup.eq_zero_iff y).2 hy)).trans (map_zero c)

/-- If all characters lift to `ℚ`, the group has no torsion. -/
theorem eq_zero_of_nsmul (hL : ∀ χ : M →+ RatCircle, Lifts χ) {m : ℕ} (hm : m ≠ 0) {x : M}
    (hx : m • x = 0) : x = 0 := by
  by_contra h
  obtain ⟨χ, -, hχ⟩ := exists_character (⊥ : AddSubgroup M) (x := x) h
  obtain ⟨ψ, hψ⟩ := hL χ
  have h₁ : m • ψ x = 0 := by rw [← map_nsmul, hx, map_zero]
  exact hχ (by rw [← hψ, (smul_eq_zero.1 h₁).resolve_left hm]; rfl)

/-- **Groups without duals.** If all characters of `M` lift to `ℚ` and `Hom(M, ℤ) = 0`, then
`M = 0`. -/
theorem subsingleton_of_lifts (hL : ∀ χ : M →+ RatCircle, Lifts χ) (hZ : ∀ φ : M →+ ℤ, φ = 0) :
    Subsingleton M := by
  -- the group is divisible
  have hd (m : ℕ) (hm : m ≠ 0) (x : M) : ∃ y, m • y = x := by
    by_contra h
    obtain ⟨χ, h₀, hχ⟩ := exists_character (nsmulAddMonoidHom (α := M) m).range (x := x) h
    obtain ⟨ψ, hψ⟩ := hL χ
    obtain ⟨φ, hφ⟩ := exists_hom_int (ψ.comp (nsmulAddMonoidHom m)) fun y ↦
      (coe_eq_zero_iff_int _).1 ((hψ _).trans (h₀ _ ⟨y, rfl⟩))
    have h₁ : m • ψ x = 0 := by
      rw [← map_nsmul]
      refine (hφ x).symm.trans ?_
      rw [hZ φ]
      exact Int.cast_zero
    exact hχ (by rw [← hψ, (smul_eq_zero.1 h₁).resolve_left hm]; rfl)
  refine subsingleton_of_forall_eq 0 fun x ↦ by_contra fun hx ↦ ?_
  obtain ⟨y, hy⟩ := hd 2 two_ne_zero x
  -- the elements with a multiple `3ᵏ m` in the subgroup generated by `x`
  let N : AddSubgroup M :=
    { carrier := {m | ∃ (k : ℕ) (a : ℤ), 3 ^ k • m = a • x}
      add_mem' := by
        rintro m m' ⟨k, a, h⟩ ⟨k', a', h'⟩
        refine ⟨k + k', 3 ^ k' * a + 3 ^ k * a', ?_⟩
        rw [smul_add, add_smul, pow_add]
        congr 1
        · rw [mul_comm, mul_smul, h, mul_smul, ← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]
        · rw [mul_smul, h', mul_smul, ← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro m ⟨k, a, h⟩
        exact ⟨k, -a, by rw [smul_neg, h, neg_smul]⟩ }
  have hyN : y ∉ N := by
    rintro ⟨k, a, h⟩
    have h₁ : ((3 : ℤ) ^ k - 2 * a) • y = 0 := by
      have h₂ : ((3 : ℤ) ^ k) • y = 3 ^ k • y := by
        rw [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]
      rw [sub_smul, h₂, h, ← hy, mul_comm, mul_smul, ← natCast_zsmul y 2, Nat.cast_ofNat, sub_self]
    have h₃ : ((3 : ℤ) ^ k - 2 * a).natAbs • y = 0 := by
      rcases Int.natAbs_eq ((3 : ℤ) ^ k - 2 * a) with h | h
      · rw [← natCast_zsmul, ← h, h₁]
      · rw [← natCast_zsmul, ← neg_eq_zero, ← neg_smul, ← h, h₁]
    have h₄ : (3 : ℤ) ^ k - 2 * a ≠ 0 := by
      have : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
      obtain ⟨b, hb⟩ := this
      omega
    refine hx ?_
    rw [← hy, eq_zero_of_nsmul hL (Int.natAbs_ne_zero.2 h₄) h₃, smul_zero]
  obtain ⟨χ, h₀, hχ⟩ := exists_character N hyN
  obtain ⟨ψ, hψ⟩ := hL χ
  have h₁ (k : ℕ) : ∃ b : ℤ, ψ x = 3 ^ k * b := by
    obtain ⟨z, hz⟩ := hd (3 ^ k) (pow_ne_zero k three_ne_zero) x
    obtain ⟨b, hb⟩ := (coe_eq_zero_iff_int _).1
      ((hψ z).trans (h₀ z ⟨k, 1, by rw [hz, one_smul]⟩))
    exact ⟨b, by rw [← hz, map_nsmul, nsmul_eq_mul, ← hb, Nat.cast_pow, Nat.cast_ofNat]⟩
  obtain ⟨b₀, hb₀⟩ := h₁ 0
  rw [pow_zero, one_mul] at hb₀
  have h₂ : b₀ = 0 := int_eq_zero_of_forall_pow_dvd (r := 3) (by norm_num) fun k ↦ by
    obtain ⟨b, hb⟩ := h₁ k
    exact ⟨b, by
      have := hb₀.symm.trans hb
      exact_mod_cast this⟩
  have h₃ : 2 • ψ y = 0 := by rw [← map_nsmul, hy, hb₀, h₂, Int.cast_zero]
  exact hχ (by rw [← hψ, (smul_eq_zero.1 h₃).resolve_left two_ne_zero]; rfl)

/-- **Groups with infinite cyclic dual.** If all characters of `M` lift to `ℚ` and
`Hom(M, ℤ) ≅ ℤ`, then `M ≅ ℤ`. -/
theorem nonempty_equiv_int (hL : ∀ χ : M →+ RatCircle, Lifts χ) (e : (M →+ ℤ) ≃+ ℤ) :
    Nonempty (M ≃+ ℤ) := by
  let φ : M →+ ℤ := e.symm 1
  have hφ (η : M →+ ℤ) : η = e η • φ := by
    apply e.injective
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one]
  have hφ₀ : φ ≠ 0 := fun h ↦ one_ne_zero ((e.apply_symm_apply 1).symm.trans
    ((congrArg e h).trans (map_zero e)))
  -- the homomorphism `φ` is onto
  obtain ⟨z, hz⟩ : ∃ z, φ z = 1 := by
    have hc : IsAddCyclic φ.range := AddSubgroup.isAddCyclic φ.range
    obtain ⟨⟨a, h₃⟩, ha⟩ := hc.exists_generator
    have hdvd (x : M) : ∃ b : ℤ, a * b = φ x := by
      obtain ⟨b, hb⟩ := ha ⟨φ x, x, rfl⟩
      have hb' : b • a = φ x := congrArg Subtype.val hb
      exact ⟨b, by rw [← hb', smul_eq_mul, mul_comm]⟩
    have ha₀ : a ≠ 0 := by
      rintro rfl
      refine hφ₀ (AddMonoidHom.ext fun x ↦ ?_)
      obtain ⟨b, hb⟩ := hdvd x
      rw [← hb, zero_mul]
      rfl
    choose f hf using hdvd
    let φ' : M →+ ℤ := AddMonoidHom.mk' f fun x y ↦ mul_left_cancel₀ ha₀ (by
      rw [hf, mul_add, hf, hf, map_add])
    have h₁ : φ = (a * e φ') • φ := by
      refine AddMonoidHom.ext fun x ↦ ?_
      have h₂ : φ' x = e φ' * φ x := DFunLike.congr_fun (hφ φ') x
      have h₃ : a * φ' x = φ x := hf x
      exact h₃.symm.trans ((congrArg (a * ·) h₂).trans (mul_assoc a (e φ') (φ x)).symm)
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra! h
      exact hφ₀ (AddMonoidHom.ext h)
    have h₂ : a * e φ' = 1 := by
      have h₃ : φ x = (a * e φ') * φ x := DFunLike.congr_fun h₁ x
      exact mul_right_cancel₀ hx (h₃.symm.trans (one_mul _).symm)
    obtain ⟨y, hy⟩ := h₃
    exact ⟨e φ' • y, by rw [map_zsmul, hy, smul_eq_mul, mul_comm, h₂]⟩
  -- the kernel of `φ` has no duals
  let q : M →+ φ.ker := AddMonoidHom.mk' (fun x ↦ ⟨x - φ x • z, by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hz, smul_eq_mul, mul_one, sub_self]⟩) fun x y ↦
      Subtype.ext (by
        change x + y - φ (x + y) • z = x - φ x • z + (y - φ y • z)
        rw [map_add, add_smul]
        abel)
  have hq (x : φ.ker) : q x = x := Subtype.ext (by
    change x.1 - φ x.1 • z = x.1
    rw [show φ x.1 = 0 from x.2, zero_smul, sub_zero])
  have hK : Subsingleton φ.ker := subsingleton_of_lifts (fun χ ↦ by
      obtain ⟨ψ, hψ⟩ := hL (χ.comp q)
      exact ⟨ψ.comp φ.ker.subtype, fun x ↦ (hψ x).trans (congrArg χ (hq x))⟩) fun η ↦ by
    refine AddMonoidHom.ext fun x ↦ ?_
    have h := DFunLike.congr_fun (hφ (η.comp q)) x.1
    change η (q x) = e (η.comp q) * φ x.1 at h
    rw [hq, show φ x.1 = 0 from x.2, mul_zero] at h
    exact h
  refine ⟨AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : φ.ker) 0), fun k ↦ ⟨k • z, ?_⟩⟩⟩
  rw [map_zsmul, hz, smul_eq_mul, mul_one]

end TopComb.RationalCharacters
