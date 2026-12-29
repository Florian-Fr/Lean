module

public import TopComb.AlgebraicHelly.ShatterSpectralFiltration
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Successive restriction and the final multiplication rank

For linear maps in a finite chain, each quotient leak can cost
at most its rank in codimension. The restricted final rank plus all
these costs bounds the original composite rank. A sum of t multiplication
images costs at most t times the rank on the lower-degree coefficient
space.
-/

@[expose] public section
noncomputable section
open Module

universe u v

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F]

section Restriction

variable {A B C : Type v} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C]

/-- Restricting a map to a subspace loses at most its codimension in rank. -/
theorem shatter_rank_le_restrict_add_codim [Module.Finite F A] (f : A →ₗ[F] B)
    (S : Submodule F A) :
    finrank F (LinearMap.range f) ≤
      finrank F (LinearMap.range (f.comp S.subtype)) + finrank F (A ⧸ S) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker f
  have h₂ := LinearMap.finrank_range_add_finrank_ker (f.comp S.subtype)
  have h₃ := S.finrank_quotient_add_finrank
  let k : LinearMap.ker (f.comp S.subtype) →ₗ[F] LinearMap.ker f :=
    S.subtype.restrict (fun _ hx => hx)
  have hk : Function.Injective k := by
    intro x y h
    have hh := congrArg (fun z : LinearMap.ker f => z.1) h
    change x.1.1 = y.1.1 at hh
    exact Subtype.ext (Subtype.ext hh)
  have h₄ := LinearMap.finrank_le_finrank_of_injective hk
  omega

/-- The rank of a composite is bounded by the rank after restriction to
a target subspace, plus the rank of the map to the target quotient. -/
theorem shatter_rank_comp_le_quotient_add [Module.Finite F A] [Module.Finite F B]
    (f : A →ₗ[F] B) (g : B →ₗ[F] C) (T : Submodule F B) :
    finrank F (LinearMap.range (g.comp f)) ≤
      finrank F (LinearMap.range (g.comp T.subtype)) +
        finrank F (LinearMap.range (T.mkQ.comp f)) := by
  let Q := T.mkQ.comp f
  let S := LinearMap.ker Q
  let h : S →ₗ[F] T := f.restrict (fun x hx => by
    change T.mkQ (f x) = 0 at hx
    exact (Submodule.Quotient.mk_eq_zero T).mp hx)
  have hcomp : (g.comp f).comp S.subtype = (g.comp T.subtype).comp h := rfl
  have h₁ := shatter_rank_le_restrict_add_codim (g.comp f) S
  have h₂ : finrank F (A ⧸ S) = finrank F (LinearMap.range Q) := Q.quotKerEquivRange.finrank_eq
  rw [hcomp,h₂] at h₁
  exact h₁.trans (Nat.add_le_add_right (shatter_rank_comp_le_left _ _) _)

/-- The leak from a mapped upper subspace into the target quotient by its
lower subspace is bounded by the induced associated-graded map. -/
theorem shatter_rank_leak_le_grade [Module.Finite F A]
    (f : A →ₗ[F] B) (S₀ S₁ : Submodule F A) (T₀ T₁ : Submodule F B)
    (_hS : S₀ ≤ S₁) (_hT : T₀ ≤ T₁)
    (h₀ : ∀ x ∈ S₀, f x ∈ T₀) (h₁ : ∀ x ∈ S₁, f x ∈ T₁) :
    finrank F (LinearMap.range (T₀.mkQ.comp (f.comp S₁.subtype))) ≤
      finrank F (LinearMap.range (Submodule.mapQ (S₀.submoduleOf S₁) (T₀.submoduleOf T₁)
        (f.restrict h₁) (fun x hx => h₀ x hx))) := by
  let G := Submodule.mapQ (S₀.submoduleOf S₁) (T₀.submoduleOf T₁)
    (f.restrict h₁) (fun x hx => h₀ x hx)
  let a : S₁ →ₗ[F] (S₁ ⧸ S₀.submoduleOf S₁) := (S₀.submoduleOf S₁).mkQ
  let b : (T₁ ⧸ T₀.submoduleOf T₁) →ₗ[F] (B ⧸ T₀) :=
    Submodule.liftQ _ (T₀.mkQ.comp T₁.subtype) (fun x hx => (Submodule.Quotient.mk_eq_zero T₀).mpr hx)
  have he : T₀.mkQ.comp (f.comp S₁.subtype) = b.comp (G.comp a) := rfl
  rw [he]
  change finrank F (LinearMap.range ((b.comp G).comp a)) ≤ finrank F (LinearMap.range G)
  have ha : Function.Surjective a := Submodule.mkQ_surjective _
  rw [shatter_range_comp_surjective _ _ ha]
  exact shatter_rank_comp_le_right _ _

end Restriction

section Stages

variable {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module F (V n)]
    [∀ n, Module.Finite F (V n)]
    {W : Type v} [AddCommGroup W] [Module F W]

/-- The descending composition of finitely many stage maps,
followed by the terminal map. -/
def shatterPersistentComposite (f : ∀ n, V (n+1) →ₗ[F] V n) (last : V 0 →ₗ[F] W) :
    (n : ℕ) → V n →ₗ[F] W
  | 0 => last
  | n+1 => (shatterPersistentComposite f last n).comp (f n)

/-- The rank of a descending composite restricted to the initial filtration
piece is at most the terminal restricted rank plus the sum of all
quotient leak ranks. No rank bound is assumed on the intervening composites. -/
theorem shatter_persistent_rank_le (f : ∀ n, V (n+1) →ₗ[F] V n)
    (last : V 0 →ₗ[F] W) (S : ∀ n, Submodule F (V n)) (n : ℕ) :
    finrank F (LinearMap.range ((shatterPersistentComposite f last n).comp (S n).subtype)) ≤
      finrank F (LinearMap.range (last.comp (S 0).subtype)) +
        ∑ j ∈ Finset.range n,
          finrank F (LinearMap.range ((S j).mkQ.comp ((f j).comp (S (j+1)).subtype))) := by
  induction n with
  | zero =>
    simp only [shatterPersistentComposite,Finset.range_zero,Finset.sum_empty,add_zero]
    exact le_rfl
  | succ n ih =>
    have h := shatter_rank_comp_le_quotient_add ((f n).comp (S (n+1)).subtype)
      (shatterPersistentComposite f last n) (S n)
    rw [Finset.sum_range_succ]
    change finrank F (LinearMap.range ((shatterPersistentComposite f last n).comp
      ((f n).comp (S (n+1)).subtype))) ≤ _
    omega

end Stages

section Multiplication

variable {A B C D : Type v} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]
    [Module.Finite F A]

/-- Rank on a subspace contained in a sum of t multiplication images
is at most t times the rank of the commuting lower-degree map. -/
theorem shatter_rank_final_multiplication {t : ℕ} (f : A →ₗ[F] B) (g : C →ₗ[F] D)
    (μ : Fin t → A →ₗ[F] C) (ν : Fin t → B →ₗ[F] D)
    (hcomm : ∀ i, g.comp (μ i) = (ν i).comp f)
    (S : Submodule F C) (hS : S ≤ ⨆ i, LinearMap.range (μ i)) :
    finrank F (LinearMap.range (g.comp S.subtype)) ≤
      t * finrank F (LinearMap.range f) := by
  classical
  let L : (Fin t → LinearMap.range f) →ₗ[F] D :=
    ∑ i, ((ν i).comp (LinearMap.range f).subtype).comp (LinearMap.proj i)
  have hle (i : Fin t) : LinearMap.range (g.comp (μ i)) ≤ LinearMap.range L := by
    rw [hcomm]
    rintro x ⟨a,rfl⟩
    let y : LinearMap.range f := ⟨f a,⟨a,rfl⟩⟩
    refine ⟨Pi.single i y,?_⟩
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      Pi.single_apply,Submodule.subtype_apply]
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [hji]
    · simp
  have hR : LinearMap.range (g.comp S.subtype) ≤ LinearMap.range L := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    apply (Submodule.map_mono hS).trans
    rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    rw [← LinearMap.range_comp]
    exact hle i
  have hL := LinearMap.finrank_range_le L
  have hcard : finrank F (Fin t → LinearMap.range f) = t * finrank F (LinearMap.range f) := by
    simp [Module.finrank_pi_fintype]
  exact (Submodule.finrank_mono hR).trans (hL.trans_eq hcard)

end Multiplication

end TopComb.AlgebraicHelly
