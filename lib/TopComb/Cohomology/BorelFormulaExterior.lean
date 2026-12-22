module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Polynomial part and localization of an Euler quotient

In the polynomial–exterior algebra of tom Dieck III.(4.37), an element differs from
its polynomial part by a nilpotent. We work over an arbitrary commutative base ring
and prove nilpotence using the filtration by exterior degree. The exterior algebra
itself need not be commutative. Thus the quotient by multiplication by the Euler
class is taken as a module, and all localizations use the central base ring.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open ExteriorAlgebra

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

section Exterior

/-- Elements of exterior degree at least `i`. -/
private def filtration (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (i : ℕ) :
    Submodule R (ExteriorAlgebra R M) :=
  ⋀[R]^i M * ⊤

private lemma filtration_succ (i : ℕ) :
    filtration R M (i + 1) = LinearMap.range (ι R) * filtration R M i := by
  simp only [filtration, exteriorPower, pow_succ', mul_assoc]

private lemma filtration_le (i : ℕ) : filtration R M (i + 1) ≤ filtration R M i := by
  simp only [filtration, exteriorPower, pow_succ, mul_assoc]
  exact mul_le_mul_right le_top _

private lemma mul_filtration (e : ExteriorAlgebra R M) (i : ℕ) (a : ExteriorAlgebra R M)
    (ha : a ∈ filtration R M i) :
    e * a ∈ filtration R M i ∧
      (e - algebraMap R _ (algebraMapInv e)) * a ∈ filtration R M (i + 1) := by
  induction e using ExteriorAlgebra.induction generalizing i a with
  | algebraMap r =>
      rw [algebraMap_leftInverse M r, sub_self, zero_mul, ← Algebra.smul_def]
      exact ⟨Submodule.smul_mem _ r ha, Submodule.zero_mem _⟩
  | ι x =>
      have hx : ι R x * a ∈ filtration R M (i + 1) := by
        rw [filtration_succ]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ x) ha
      refine ⟨filtration_le i hx, ?_⟩
      simpa only [algebraMapInv, lift_ι_apply, LinearMap.zero_apply, map_zero, sub_zero] using hx
  | mul x y ihx ihy =>
      obtain ⟨hy, hy'⟩ := ihy i a ha
      rw [mul_assoc, map_mul, map_mul, show x * y - algebraMap R _ (algebraMapInv x) *
          algebraMap R _ (algebraMapInv y) =
          (x - algebraMap R _ (algebraMapInv x)) * y + algebraMap R _ (algebraMapInv x) *
            (y - algebraMap R _ (algebraMapInv y)) by
              rw [sub_mul, mul_sub, sub_add_sub_cancel], add_mul, mul_assoc, mul_assoc,
        ← Algebra.smul_def]
      exact ⟨(ihx i _ hy).1, Submodule.add_mem _ (ihx i _ hy).2
        (Submodule.smul_mem _ _ hy')⟩
  | add x y ihx ihy =>
      rw [map_add, map_add, add_sub_add_comm, add_mul, add_mul]
      exact ⟨Submodule.add_mem _ (ihx i a ha).1 (ihy i a ha).1,
        Submodule.add_mem _ (ihx i a ha).2 (ihy i a ha).2⟩

/-- For an exterior algebra on `d` generators, the augmentation ideal has nilpotence
bound `d + 1`. We give the bound on each element without requiring a free module. -/
theorem exterior_sub_pow {ι : Type*} [Finite ι] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) (e : ExteriorAlgebra R M) :
    (e - algebraMap R _ (algebraMapInv e)) ^ (Nat.card ι + 1) = 0 := by
  have h (i : ℕ) : (e - algebraMap R _ (algebraMapInv e)) ^ i ∈ filtration R M i := by
    induction i with
    | zero => simp [filtration, exteriorPower]
    | succ i ih =>
        rw [pow_succ']
        exact (mul_filtration e i _ ih).2
  have : Subsingleton (⋀[R]^(Nat.card ι + 1) M) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg _ (Nat.lt_succ_self _)
  have hb : ⋀[R]^(Nat.card ι + 1) M = ⊥ := Submodule.eq_bot_of_subsingleton
  simpa only [filtration, hb, Submodule.bot_mul, Submodule.mem_bot] using h (Nat.card ι + 1)

/-- The positive exterior-degree part is nilpotent, as in III.(4.37). -/
theorem exterior_nilpotent [Module.Finite R M] (e : ExteriorAlgebra R M) :
    IsNilpotent (e - algebraMap R _ (algebraMapInv e)) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  exact ⟨_, exterior_sub_pow g hg e⟩

end Exterior

variable {E : Type*} [Ring E] [Algebra R E]

/-- A polynomial projection whose augmentation ideal consists of nilpotents. -/
structure Projection (R E : Type*) [CommRing R] [Ring E] [Algebra R E] where
  part : E →ₐ[R] R
  nil : ∀ e : E, IsNilpotent (e - algebraMap R E (part e))

/-- The polynomial-only case, including tori and elementary abelian 2-groups. -/
def polynomial (R : Type*) [CommRing R] : Projection R R where
  part := AlgHom.id R R
  nil e := by simp

/-- The polynomial–exterior case, including elementary abelian groups at odd primes. -/
def exterior (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Projection R (ExteriorAlgebra R M) where
  part := algebraMapInv
  nil := exterior_nilpotent

/-- The Euler quotient, i.e. the cokernel of multiplication by `e`. -/
abbrev Cokernel (R : Type*) [CommRing R] [Algebra R E] (e : E) :=
  E ⧸ LinearMap.range (LinearMap.mulLeft R e)

/-- Restriction to the Euler quotient followed by localization. -/
def residue (S : Submonoid R) (e : E) : E →ₗ[R] LocalizedModule S (Cokernel R e) :=
  (LocalizedModule.mkLinearMap S _).comp (LinearMap.range (LinearMap.mulLeft R e)).mkQ

theorem residue_eq_zero_iff (S : Submonoid R) (e x : E) :
    residue S e x = 0 ↔ ∃ s ∈ S, e ∣ s • x := by
  rw [residue, LinearMap.comp_apply, ← LinearMap.mem_ker, LocalizedModule.mem_ker_mkLinearMap_iff]
  simp only [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ, LinearMap.mem_range,
    LinearMap.mulLeft_apply]
  simp only [dvd_def, eq_comm]

theorem residue_self (S : Submonoid R) (e : E) : residue S e e = 0 :=
  (residue_eq_zero_iff S e e).mpr ⟨1, S.one_mem, by rw [one_smul]⟩

theorem Projection.dvd_of_residue_zero (π : Projection R E) (S : Submonoid R)
    {e x : E} (h : residue S e x = 0) :
    ∃ s ∈ S, π.part e ∣ s * π.part x := by
  obtain ⟨s, hs, y, hy⟩ := (residue_eq_zero_iff S e x).mp h
  refine ⟨s, hs, π.part y, ?_⟩
  simpa only [map_smul, smul_eq_mul, map_mul] using congrArg π.part hy

/-- The Euler quotient vanishes after localization precisely when the polynomial
part of `e` divides some denominator. This works for the full exterior algebra. -/
theorem Projection.vanishing_iff (π : Projection R E) (S : Submonoid R) (e : E) :
    Subsingleton (LocalizedModule S (Cokernel R e)) ↔ ∃ s ∈ S, π.part e ∣ s := by
  constructor
  · intro h
    simpa only [map_one, mul_one] using π.dvd_of_residue_zero S
      (Subsingleton.elim (residue S e 1) 0)
  rintro ⟨s, hs, r, hr⟩
  obtain ⟨m, hm⟩ := (π.nil e).neg
  rw [neg_sub] at hm
  have hd : e ∣ (algebraMap R E (π.part e)) ^ m := by
    have h : Commute (algebraMap R E (π.part e)) (algebraMap R E (π.part e) - e) :=
      Algebra.commutes _ _
    simpa only [sub_sub_cancel, hm, sub_zero] using h.sub_dvd_pow_sub_pow m
  rw [LocalizedModule.subsingleton_iff]
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    refine ⟨s ^ m, S.pow_mem hs m, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
      Algebra.smul_def, hr, map_pow, map_mul]
    obtain ⟨z, hz⟩ := hd
    refine ⟨z * (algebraMap R E r) ^ m * y, ?_⟩
    rw [LinearMap.mulLeft_apply, Commute.mul_pow (show Commute (algebraMap R E (π.part e))
      (algebraMap R E r) from Algebra.commutes _ _) m, hz, mul_assoc, mul_assoc, mul_assoc]

end TopComb.BorelFormula
