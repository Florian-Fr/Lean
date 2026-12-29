module

public import TopComb.AlgebraicHelly.ShatterDoubleComplex
public import TopComb.SpectralSequence.Filtered

/-! # Column filtration and leading-column quotient -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
universe u v
namespace TopComb.AlgebraicHelly.ShatterDoubleComplex
variable {F : Type u} [Field F] [CharP F 2] (B : ShatterDoubleComplex.{u,v} F)

/-- The decreasing column filtration. -/
def filtration : CochainFiltration B.total where
  sub p n :=
    { carrier := {x | ∀ a q, a < p → x.1 a q = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := by
        intro x y hx hy a q ha
        change x.1 a q + y.1 a q = 0
        rw [hx a q ha,hy a q ha,zero_add]
      smul_mem' := by
        intro k x hx a q ha
        change k • x.1 a q = 0
        rw [hx a q ha,smul_zero] }
  anti hp n := by intro x hx a q ha; exact hx a q (lt_of_lt_of_le ha hp)
  d_mem p n m x hx := by
    by_cases hn : n+1=m
    · intro a q ha
      have hh := B.total_d_apply hn x
      rw [hh,B.D_apply,B.v_apply,B.h_apply,hx a _ ha,
        hx (a-1) q (by omega),map_zero,map_zero,zero_add]
    · have he : B.total.d n m = 0 := B.total.shape n m hn
      rw [he]
      intro a q ha
      rfl

/-- Vanishing of coefficients outside a fixed column range bounds the
filtration, independently of the possible vertical degrees. -/
theorem filtration_finite (a b : ℤ)
    (hzero : ∀ p q, p < a ∨ b < p → Subsingleton (B.V p q)) :
    B.filtration.IsFiniteBetween a b := by
  constructor
  · intro n
    apply top_unique
    intro x _ p q hp
    let := hzero p q (Or.inl hp)
    exact Subsingleton.elim _ _
  · intro n
    apply le_bot_iff.mp
    intro x hx
    apply Subtype.ext
    funext p q
    by_cases hp : p < b+1
    · exact hx p q hp
    · let := hzero p q (Or.inr (by omega))
      exact Subsingleton.elim _ _

/-- The horizontal differential has zero projection to the lowest
allowed column. -/
theorem project_h_eq_zero (p n : ℤ) (x : B.filtration.sub p n) :
    B.project p (B.h x.1.1) = 0 := by
  funext a q
  by_cases ha : a=p
  · subst a
    rw [project_apply,ite_eq_left rfl,h_apply,x.2 (p-1) q (by omega),map_zero]
    rfl
  · simp [project_apply,ha]

/-- The quotient cochain map from the filtered piece to its leading column. -/
def columnProjection (p : ℤ) : B.filtration.piece p ⟶ B.column p where
  f n := ModuleCat.ofHom ((B.project p).comp (((B.Diag n).subtype).comp (B.filtration.sub p n).subtype) |>.codRestrict
    _ (fun x => B.project_diag p x.1.2))
  comm' n m hn := by
    have hn' : n+1=m := hn
    apply ModuleCat.hom_ext
    ext x : 1
    apply Subtype.ext
    change ((B.column p).d n m ⟨B.project p x.1.1,B.project_diag p x.1.2⟩).1 =
      B.project p (B.total.d n m x.1).1
    have hh₁ := B.total_d_apply hn' x.1
    have hh₂ := B.column_d_apply p hn' ⟨B.project p x.1.1,B.project_diag p x.1.2⟩
    rw [hh₁,hh₂]
    change _ = B.project p (B.v x.1.1 + B.h x.1.1)
    rw [map_add,B.project_h_eq_zero p n x,add_zero,B.project_v]

theorem columnProjection_surjective (p n : ℤ) : Function.Surjective ((B.columnProjection p).f n) := by
  intro x
  have hx : (⟨x.1,x.2.1⟩ : B.Diag n) ∈ B.filtration.sub p n := by
    intro a q ha
    exact x.2.2 a q (by omega)
  refine ⟨⟨⟨x.1,x.2.1⟩,hx⟩,?_⟩
  apply Subtype.ext
  funext a q
  by_cases ha : a=p
  · change B.project p x.1 a q = x.1 a q
    rw [project_apply,ite_eq_left ha]
  · change B.project p x.1 a q = x.1 a q
    rw [project_apply,ite_eq_right ha,x.2.2 a q ha]

theorem columnProjection_ker (p n : ℤ) (x : B.filtration.sub p n) :
    (B.columnProjection p).f n x = 0 ↔ x.1 ∈ B.filtration.sub (p+1) n := by
  constructor
  · intro h a q ha
    by_cases he : a=p
    · have hh := congrArg (fun y : B.ColumnDiag p n => y.1 a q) h
      change B.project p x.1.1 a q = 0 at hh
      simpa [project_apply,he] using hh
    · exact x.2 a q (by omega)
  · intro h
    apply Subtype.ext
    funext a q
    change B.project p x.1.1 a q = 0
    by_cases ha : a=p
    · rw [project_apply,ite_eq_left ha,h a q (by omega)]
    · rw [project_apply,ite_eq_right ha]


end TopComb.AlgebraicHelly.ShatterDoubleComplex
