import SphericalRips.RipsSymGroup
import SphericalRips.RipsPolygon
import SphericalRips.RipsScales
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The symmetry group of the regular odd polygon

The dihedral group `D_p = DihedralGroup p` acts on `ZMod p` by `r a : x ↦ x + a` and
`sr a : x ↦ -a - x` (`dihedralPerm`); the action is faithful for `p ≥ 3`, and its image is the
automorphism group of the `p`-cycle (`exists_dihedralPerm_eq_of_adj`). Indexing the regular
`p`-gon by `ZMod p` (`polyM`, same point set as `poly p`), the label permutations preserving the
Gram matrix are exactly the dihedral ones, so

* `polySymmEquiv : DihedralGroup p ≃* symmGroup (poly p)` (odd `p ≥ 3`): the orthogonal symmetry
  group of the regular `p`-gon is `D_p`, with `r a` rotating and `sr a` reflecting the labels;
* the rotations have determinant `1` and the reflections determinant `-1`
  (`isoDet_polySymmEquiv`), so the orientation-preserving subgroup is `C_p`
  (`polySymmPlusEquiv : Multiplicative (ZMod p) ≃* symmGroupPlus (poly p)`).

This is the input "the rigid regular `p`-gon, whose reflections have determinant `-1` and whose
rotation group is `C_p`" of the proof of `prop:circle`.

The determinant computation is generic (`dihedral_hom_eq_sign`): a homomorphism `D_p → ℝ` for
odd `p` that is `-1` on one reflection is the sign character.
-/

noncomputable section

open Real Finset DihedralGroup
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The dihedral action on `ZMod p` -/

section Dihedral

variable {p : ℕ}

/-- `r a : x ↦ x + a`, `sr a : x ↦ -a - x`. -/
def dihedralFun : DihedralGroup p → ZMod p → ZMod p
  | .r a, x => x + a
  | .sr a, x => -a - x

@[simp] theorem dihedralFun_r (a x : ZMod p) : dihedralFun (r a) x = x + a := rfl
@[simp] theorem dihedralFun_sr (a x : ZMod p) : dihedralFun (sr a) x = -a - x := rfl

theorem dihedralFun_mul (g h : DihedralGroup p) (x : ZMod p) :
    dihedralFun (g * h) x = dihedralFun g (dihedralFun h x) := by
  rcases g with a | a <;> rcases h with b | b <;>
    simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, dihedralFun_r, dihedralFun_sr] <;> ring

theorem dihedralFun_one (x : ZMod p) : dihedralFun (1 : DihedralGroup p) x = x := by
  rw [one_def, dihedralFun_r, add_zero]

/-- The dihedral action as a homomorphism to the permutations of `ZMod p`. -/
def dihedralPerm (p : ℕ) : DihedralGroup p →* Equiv.Perm (ZMod p) where
  toFun g :=
    { toFun := dihedralFun g
      invFun := dihedralFun g⁻¹
      left_inv := fun x => by rw [← dihedralFun_mul, inv_mul_cancel, dihedralFun_one]
      right_inv := fun x => by rw [← dihedralFun_mul, mul_inv_cancel, dihedralFun_one] }
  map_one' := by ext x; exact dihedralFun_one x
  map_mul' g h := by ext x; exact dihedralFun_mul g h x

@[simp] theorem dihedralPerm_apply (g : DihedralGroup p) (x : ZMod p) :
    dihedralPerm p g x = dihedralFun g x := rfl

theorem two_ne_zero_zmod (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem one_ne_neg_one_zmod (hp : 3 ≤ p) : (1 : ZMod p) ≠ -1 := by
  intro h; apply two_ne_zero_zmod hp
  linear_combination h

/-- The dihedral action is faithful for `p ≥ 3`. -/
theorem dihedralPerm_injective (hp : 3 ≤ p) : Function.Injective (dihedralPerm p) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h : ∀ x, dihedralFun g x = x := fun x => by
    rw [← dihedralPerm_apply, hg]; rfl
  rcases g with a | a
  · have := h 0; simp only [dihedralFun_r, zero_add] at this; rw [this, r_zero]
  · have h0 := h 0; have h1 := h 1
    simp only [dihedralFun_sr, sub_zero, neg_eq_zero] at h0 h1
    rw [h0] at h1
    exact absurd (by linear_combination -h1) (two_ne_zero_zmod hp)

/-- **Automorphisms of the `p`-cycle.** A permutation of `ZMod p` (`p ≥ 3`) moving every pair of
consecutive elements to consecutive elements is dihedral. -/
theorem exists_dihedralPerm_eq_of_adj [NeZero p] (hp : 3 ≤ p) (σ : Equiv.Perm (ZMod p))
    (hσ : ∀ a, σ (a + 1) = σ a + 1 ∨ σ (a + 1) = σ a - 1) :
    ∃ g : DihedralGroup p, dihedralPerm p g = σ := by
  set c := σ 0
  have h2 := two_ne_zero_zmod hp
  -- the step `e = ±1`
  have key : ∀ e : ZMod p, (e = 1 ∨ e = -1) → σ 1 = c + e →
      ∀ n : ℕ, σ n = c + e * n ∧ σ (n + 1) = c + e * (n + 1) := by
    intro e he h1 n
    induction n with
    | zero => simp [c, h1]
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have hs := hσ ((n : ZMod p) + 1)
      push_cast
      rcases hs with hs | hs <;> rcases he with rfl | rfl
      · rw [hs, ih.2]; ring
      · exfalso
        have : σ ((n : ZMod p) + 1 + 1) = σ n := by rw [hs, ih.2, ih.1]; ring
        have := σ.injective this
        exact h2 (by linear_combination this)
      · exfalso
        have : σ ((n : ZMod p) + 1 + 1) = σ n := by rw [hs, ih.2, ih.1]; ring
        have := σ.injective this
        exact h2 (by linear_combination this)
      · rw [hs, ih.2]; ring
  have h0 := hσ 0
  rw [zero_add] at h0
  have hall : ∀ e : ZMod p, (e = 1 ∨ e = -1) → σ 1 = c + e → ∀ a, σ a = c + e * a := by
    intro e he h1 a
    have := (key e he h1 a.val).1
    rwa [ZMod.natCast_zmod_val] at this
  rcases h0 with h0 | h0
  · refine ⟨r c, Equiv.ext fun a => ?_⟩
    rw [hall 1 (Or.inl rfl) h0 a, dihedralPerm_apply, dihedralFun_r]; ring
  · refine ⟨sr (-c), Equiv.ext fun a => ?_⟩
    rw [hall (-1) (Or.inr rfl) (by rw [h0]; ring) a, dihedralPerm_apply, dihedralFun_sr]; ring

/-- The sign character of `D_p`: `1` on rotations, `-1` on reflections. -/
def dihedralSign (p : ℕ) : DihedralGroup p →* ℤˣ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' g h := by rcases g with a | a <;> rcases h with b | b <;> simp

@[simp] theorem dihedralSign_r (a : ZMod p) : dihedralSign p (r a) = 1 := rfl
@[simp] theorem dihedralSign_sr (a : ZMod p) : dihedralSign p (sr a) = -1 := rfl

/-- A real number whose odd power is one is one. -/
theorem eq_one_of_pow_odd {t : ℝ} {n : ℕ} (hn : Odd n) (h : t ^ n = 1) : t = 1 := by
  rcases le_or_gt 0 t with h0 | h0
  · exact (pow_eq_one_iff_of_nonneg h0 (by obtain ⟨k, rfl⟩ := hn; omega)).mp h
  · exact absurd h (by have := hn.pow_neg h0 (n := n); linarith)

/-- For odd `p`, a homomorphism `D_p → ℝ` taking the value `-1` at `sr 0` is the sign
character. -/
theorem dihedral_hom_eq_sign (hp : Odd p) (φ : DihedralGroup p →* ℝ) (h : φ (sr 0) = -1)
    (g : DihedralGroup p) : φ g = ((dihedralSign p g : ℤ) : ℝ) := by
  have hr : ∀ a : ZMod p, φ (r a) = 1 := by
    intro a
    apply eq_one_of_pow_odd hp
    rw [← map_pow, r_pow]
    have : a * (p : ZMod p) = 0 := by rw [ZMod.natCast_self, mul_zero]
    rw [this, r_zero, map_one]
  rcases g with a | a
  · rw [hr, dihedralSign_r]; simp
  · have : sr a = sr 0 * r a := by rw [sr_mul_r, zero_add]
    rw [this, map_mul, h, hr, map_mul (dihedralSign p), dihedralSign_sr, dihedralSign_r]; simp

end Dihedral

/-! ## The polygon indexed by `ZMod p` -/

section PolyM

variable {p : ℕ}

/-- The regular `p`-gon indexed by `ZMod p`. -/
def polyM (p : ℕ) (a : ZMod p) : Eu 2 := polyZ p (a.val : ℤ)

theorem polyM_intCast [NeZero p] (k : ℤ) : polyM p (k : ZMod p) = polyZ p k := by
  rw [polyM, ZMod.val_intCast, polyZ_emod p (NeZero.pos p)]

theorem exists_intCast_eq (a : ZMod p) : ∃ k : ℤ, (k : ZMod p) = a :=
  ⟨_, ZMod.intCast_zmod_cast a⟩

theorem inner_polyM_intCast [NeZero p] (k l : ℤ) :
    ⟪polyM p (k : ZMod p), polyM p (l : ZMod p)⟫ = cos (2 * π * (k - l) / p) := by
  rw [polyM_intCast, polyM_intCast, inner_polyZ]

theorem polyM_unit : IsUnit (polyM p) := fun _ => norm_polyZ p _

theorem polyM_one [NeZero p] : polyM p 1 = polyZ p 1 := by
  simpa using polyM_intCast (p := p) 1

theorem polyM_neg_one [NeZero p] : polyM p (-1) = polyZ p (-1) := by
  simpa using polyM_intCast (p := p) (-1)

theorem polyM_zero [NeZero p] : polyM p 0 = polyZ p 0 := by
  simpa using polyM_intCast (p := p) 0

theorem range_polyM [NeZero p] : Set.range (polyM p) = Set.range (poly p) := by
  ext v; constructor
  · rintro ⟨a, rfl⟩; exact ⟨⟨a.val, ZMod.val_lt a⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(i.val : ℤ), ?_⟩
    rw [polyM_intCast]; rfl

theorem polyM_injective [NeZero p] : Function.Injective (polyM p) := by
  intro a b hab
  obtain ⟨k, rfl⟩ := exists_intCast_eq a
  obtain ⟨l, rfl⟩ := exists_intCast_eq b
  have h1 : ⟪polyM p (k : ZMod p), polyM p (l : ZMod p)⟫ = 1 := by
    rw [hab, real_inner_self_eq_norm_sq, polyM_unit, one_pow]
  rw [inner_polyM_intCast, Real.cos_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e : ((k - l : ℤ) : ℝ) = ((n * p : ℤ) : ℝ) := by
    push_cast
    field_simp at hn
    nlinarith [pi_pos]
  have e' : k - l = n * p := by exact_mod_cast e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-n, by linear_combination -e'⟩

/-- Consecutive vertices: an inner product `cos(2π/p)` forces adjacency in the cycle. -/
theorem adj_of_inner_polyM [NeZero p] {a b : ZMod p}
    (h : ⟪polyM p a, polyM p b⟫ = cos (2 * π / p)) : b = a + 1 ∨ b = a - 1 := by
  obtain ⟨k, rfl⟩ := exists_intCast_eq a
  obtain ⟨l, rfl⟩ := exists_intCast_eq b
  rw [inner_polyM_intCast, Real.cos_eq_cos_iff] at h
  obtain ⟨n, hn | hn⟩ := h
  · -- `1 = n p + (k - l)`
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have e : ((k - l : ℤ) : ℝ) = ((1 - n * p : ℤ) : ℝ) := by
      push_cast
      field_simp at hn
      nlinarith [pi_pos]
    have e' : k - l = 1 - n * p := by exact_mod_cast e
    right
    have : ((l : ℤ) : ZMod p) = ((k - 1 + n * p : ℤ) : ZMod p) := by congr 1; linarith
    rw [this]; push_cast; rw [ZMod.natCast_self]; ring
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have e : ((k - l : ℤ) : ℝ) = ((n * p - 1 : ℤ) : ℝ) := by
      push_cast
      field_simp at hn
      nlinarith [pi_pos]
    have e' : k - l = n * p - 1 := by exact_mod_cast e
    left
    have : ((l : ℤ) : ZMod p) = ((k + 1 - n * p : ℤ) : ZMod p) := by congr 1; linarith
    rw [this]; push_cast; rw [ZMod.natCast_self]; ring

theorem inner_polyM_add_one [NeZero p] (a : ZMod p) :
    ⟪polyM p (a + 1), polyM p a⟫ = cos (2 * π / p) := by
  obtain ⟨k, rfl⟩ := exists_intCast_eq a
  have : (k : ZMod p) + 1 = ((k + 1 : ℤ) : ZMod p) := by push_cast; ring
  rw [this, inner_polyM_intCast]; congr 1; push_cast; ring

/-- The dihedral permutations preserve the Gram matrix of the polygon. -/
theorem dihedralPerm_mem_gramPerms [NeZero p] (g : DihedralGroup p) :
    dihedralPerm p g ∈ gramPerms (polyM p) := by
  intro a b
  obtain ⟨k, rfl⟩ := exists_intCast_eq a
  obtain ⟨l, rfl⟩ := exists_intCast_eq b
  rcases g with c | c <;> obtain ⟨m, rfl⟩ := exists_intCast_eq c
  · simp only [dihedralPerm_apply, dihedralFun_r]
    rw [← Int.cast_add, ← Int.cast_add, inner_polyM_intCast, inner_polyM_intCast]
    congr 1; push_cast; ring
  · simp only [dihedralPerm_apply, dihedralFun_sr]
    rw [← Int.cast_neg, ← Int.cast_sub, ← Int.cast_sub, inner_polyM_intCast, inner_polyM_intCast,
      ← cos_neg]
    congr 1; push_cast; ring

/-- The Gram-preserving permutations of the regular `p`-gon (`p ≥ 3`) are the dihedral ones. -/
theorem range_dihedralPerm_poly [NeZero p] (hp : 3 ≤ p) :
    (dihedralPerm p).range = gramPerms (polyM p) := by
  ext σ
  constructor
  · rintro ⟨g, rfl⟩; exact dihedralPerm_mem_gramPerms g
  · intro hσ
    obtain ⟨g, hg⟩ := exists_dihedralPerm_eq_of_adj hp σ fun a => by
      have h := hσ (a + 1) a
      rw [inner_polyM_add_one] at h
      rcases adj_of_inner_polyM h with h' | h'
      · right; rw [h']; ring
      · left; rw [h']; ring
    exact ⟨g, hg⟩

/-- The vertices `±1` of an odd polygon (`p ≥ 3`) span the plane. -/
theorem span_polyM_pm_one [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    Submodule.span ℝ {polyM p 1, polyM p (-1)} = ⊤ := by
  apply span_pair_eq_top (polyM_unit 1) (polyM_unit (-1))
  · intro h
    have : polyM p 1 = polyM p (-1) := by
      have h' : ‖polyM p 1 - polyM p (-1)‖ ^ 2 = 0 := by
        rw [@norm_sub_sq_real, h, polyM_unit, polyM_unit]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h'))
    exact one_ne_neg_one_zmod hp3 (polyM_injective this)
  · intro h
    have e : ⟪polyM p 1, polyM p (-1)⟫ = cos (2 * π * (2 : ℤ) / p) := by
      rw [polyM_one, polyM_neg_one, inner_polyZ]
      congr 1; push_cast; ring
    have h1 := neg_cos_le_cos p hp 2
    have h2 := cos_pi_div_lt_one (p := p) (by omega)
    rw [← e, h] at h1; linarith

theorem span_polyM [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    Submodule.span ℝ (Set.range (polyM p)) = ⊤ := by
  rw [eq_top_iff, ← span_polyM_pm_one hp hp3]
  apply Submodule.span_mono
  rintro v (rfl | rfl) <;> exact ⟨_, rfl⟩

end PolyM

/-! ## The symmetry group `D_p` and the rotation group `C_p` -/

section PolySymm

variable {p : ℕ} [NeZero p]

/-- **The symmetry group of the regular odd `p`-gon is `D_p`.** -/
def polySymmEquiv (hp : Odd p) (hp3 : 3 ≤ p) : DihedralGroup p ≃* symmGroup (polyM p) :=
  symmEquivOf polyM_injective (span_polyM hp hp3) (dihedralPerm p)
    (dihedralPerm_injective hp3) (range_dihedralPerm_poly hp3)

theorem polySymmEquiv_apply (hp : Odd p) (hp3 : 3 ≤ p) (g : DihedralGroup p) (a : ZMod p) :
    (polySymmEquiv hp hp3 g : OrthEu 2) (polyM p a) = polyM p (dihedralFun g a) :=
  symmEquivOf_apply _ _ _ _ _ g a

theorem symmGroup_poly_eq : symmGroup (poly p) = symmGroup (polyM p) :=
  symmGroup_congr range_polyM.symm

theorem symmGroupPlus_poly_eq : symmGroupPlus (poly p) = symmGroupPlus (polyM p) :=
  symmGroupPlus_congr range_polyM.symm

/-- Rotations have determinant `1`, reflections determinant `-1`. -/
theorem isoDet_polySymmEquiv (hp : Odd p) (hp3 : 3 ≤ p) (g : DihedralGroup p) :
    isoDet 2 (polySymmEquiv hp hp3 g) = ((dihedralSign p g : ℤ) : ℝ) := by
  refine dihedral_hom_eq_sign hp ((isoDet 2).comp ((symmGroup (polyM p)).subtype.comp
    (polySymmEquiv hp hp3).toMonoidHom)) ?_ g
  -- `sr 0` exchanges the vertices `±1` and fixes the vertex `0`
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom]
  have hap := polySymmEquiv_apply hp hp3 (sr 0)
  apply isoDet_eq_neg_one_of_swap (u := polyM p 1) (v := polyM p (-1)) (T := {polyM p 0})
  · intro h; exact one_ne_neg_one_zmod hp3 (polyM_injective h)
  · rw [polyM_unit, polyM_unit]
  · rw [hap]; simp
  · rw [hap]; simp
  · rintro w rfl
    refine ⟨by rw [hap]; simp, ?_⟩
    rw [inner_sub_left, polyM_one, polyM_neg_one, polyM_zero, inner_polyZ, inner_polyZ,
      ← cos_neg (2 * π * (((-1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / p)]
    push_cast; ring_nf
  · rw [eq_top_iff, ← span_polyM_pm_one hp hp3]
    apply Submodule.span_mono
    rintro v (rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- The reflections of the polygon have determinant `-1`. -/
theorem exists_polySymm_det_neg (hp : Odd p) (hp3 : 3 ≤ p) :
    ∃ g ∈ symmGroup (poly p), isoDet 2 g = -1 :=
  ⟨polySymmEquiv hp hp3 (sr 0), by rw [symmGroup_poly_eq]; exact (polySymmEquiv hp hp3 (sr 0)).2,
    by rw [isoDet_polySymmEquiv]; simp⟩

/-- The rotation subgroup: `a ↦ r a`. -/
def rotHom (p : ℕ) : Multiplicative (ZMod p) →* DihedralGroup p where
  toFun a := r a.toAdd
  map_one' := rfl
  map_mul' _ _ := (r_mul_r _ _).symm

omit [NeZero p] in
theorem rotHom_injective : Function.Injective (rotHom p) := by
  intro _ _ h; exact Multiplicative.toAdd.injective (r.inj h)

omit [NeZero p] in
/-- If the symmetry group of `x` is `D_p` with rotations of determinant `1` and reflections of
determinant `-1`, then the orientation-preserving symmetries are exactly the rotations. -/
theorem mem_plus_iff_of_dihedral {m : ℕ} {ι : Type*} {x : ι → Eu m}
    (e : DihedralGroup p ≃* symmGroup x)
    (he : ∀ g, isoDet m (e g) = ((dihedralSign p g : ℤ) : ℝ)) (g : DihedralGroup p) :
    (e g : OrthEu m) ∈ symmGroupPlus x ↔ ∃ a, g = r a := by
  rw [mem_symmGroupPlus, he]
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨a, ha⟩ => ⟨(e g).2, by rw [ha]; simp⟩⟩
  rcases g with a | a
  · exact ⟨a, rfl⟩
  · simp at h; norm_num at h

omit [NeZero p] in
/-- Under the same hypotheses, the orientation-preserving symmetry group is `C_p`. -/
def plusEquivOfDihedral {m : ℕ} {ι : Type*} {x : ι → Eu m} (e : DihedralGroup p ≃* symmGroup x)
    (he : ∀ g, isoDet m (e g) = ((dihedralSign p g : ℤ) : ℝ)) :
    Multiplicative (ZMod p) ≃* symmGroupPlus x :=
  let φ : Multiplicative (ZMod p) →* OrthEu m :=
    (symmGroup x).subtype.comp (e.toMonoidHom.comp (rotHom p))
  have hφ : Function.Injective φ := by
    intro a b h
    exact rotHom_injective (e.injective (Subtype.ext h))
  have hrange : φ.range = symmGroupPlus x := by
    ext g; constructor
    · rintro ⟨a, rfl⟩
      exact (mem_plus_iff_of_dihedral e he _).mpr ⟨a.toAdd, rfl⟩
    · intro hg
      obtain ⟨d, hd⟩ := e.surjective ⟨g, hg.1⟩
      have : (e d : OrthEu m) ∈ symmGroupPlus x := by rw [hd]; exact hg
      obtain ⟨a, rfl⟩ := (mem_plus_iff_of_dihedral e he d).mp this
      refine ⟨Multiplicative.ofAdd a, ?_⟩
      change ((e (r a) : symmGroup x) : OrthEu m) = g
      rw [hd]
  (MonoidHom.ofInjective hφ).trans (MulEquiv.subgroupCongr hrange)

omit [NeZero p] in
theorem plusEquivOfDihedral_apply {m : ℕ} {ι : Type*} {x : ι → Eu m}
    (e : DihedralGroup p ≃* symmGroup x)
    (he : ∀ g, isoDet m (e g) = ((dihedralSign p g : ℤ) : ℝ)) (a : Multiplicative (ZMod p)) :
    (plusEquivOfDihedral e he a : OrthEu m) = e (r a.toAdd) := rfl

theorem polySymmEquiv_mem_plus_iff (hp : Odd p) (hp3 : 3 ≤ p) (g : DihedralGroup p) :
    (polySymmEquiv hp hp3 g : OrthEu 2) ∈ symmGroupPlus (polyM p) ↔ ∃ a, g = r a :=
  mem_plus_iff_of_dihedral _ (isoDet_polySymmEquiv hp hp3) g

/-- **The orientation-preserving symmetry group of the regular odd polygon is `C_p`.** -/
def polySymmPlusEquiv (hp : Odd p) (hp3 : 3 ≤ p) :
    Multiplicative (ZMod p) ≃* symmGroupPlus (polyM p) :=
  plusEquivOfDihedral _ (isoDet_polySymmEquiv hp hp3)

theorem polySymmPlusEquiv_apply (hp : Odd p) (hp3 : 3 ≤ p) (a : Multiplicative (ZMod p))
    (b : ZMod p) :
    (polySymmPlusEquiv hp hp3 a : OrthEu 2) (polyM p b) = polyM p (b + a.toAdd) :=
  polySymmEquiv_apply hp hp3 (r a.toAdd) b

end PolySymm

end SphericalRips
