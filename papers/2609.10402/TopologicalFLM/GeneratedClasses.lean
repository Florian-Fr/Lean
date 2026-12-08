module

public import TopologicalFLM.CohomologyFactor
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov

open CategoryTheory MonoidalCategory
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev Coeff := ModuleCat.{0} ℤ
abbrev integers : Coeff := ModuleCat.of ℤ ℤ
section
variable {M A B : Coeff} {p q d r : ℕ}
def cup (μ : M ⊗ A ⟶ B) (h : p+q=d) (x : H X M p) (y : H X A q) : H X B d :=
  (TopCat.of X).singularCup ℤ (λ_ integers).inv μ p q d h x y
theorem natural_cup (f : C(X,Y)) (μ : M ⊗ A ⟶ B) (h : p+q=d) (x : H Y M p) (y : H Y A q) :
    pull f B d (cup μ h x y) = cup μ h (pull f M p x) (pull f A q y) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) ℤ (λ_ integers).inv μ p q d h x y).symm

end
/-- Finite expressions in low-degree singular cohomology classes, including
sums and cup products with arbitrary bilinear coefficient pairings. -/
inductive Generated (X : Type) [TopologicalSpace X] (r : ℕ) : (M : Coeff) → (d : ℕ) → H X M d → Prop
  | input {M d} (x : H X M d) (h : d ≤ r) : Generated X r M d x
  | zero {M d} : Generated X r M d 0
  | add {M d x y} : Generated X r M d x → Generated X r M d y → Generated X r M d (x+y)
  | neg {M d x} : Generated X r M d x → Generated X r M d (-x)
  | mul {M A B p q d x y} (μ : M ⊗ A ⟶ B) (h : p+q=d) :
      Generated X r M p x → Generated X r A q y → Generated X r B d (cup μ h x y)
variable {M A B : Coeff} {p q d r : ℕ}
theorem Generated.map (f : C(X,Y)) {x : H Y M d} (h : Generated Y r M d x) : Generated X r M d (pull f M d x) := by
  induction h with
  | input x h => exact .input _ h
  | zero => rw [map_zero];exact .zero
  | add _ _ h h' => rw [map_add];exact .add h h'
  | neg _ h => rw [map_neg];exact .neg h
  | mul μ e _ _ h h' => rw [natural_cup];exact .mul μ e h h'

theorem Generated.lift {f : C(X,Y)} (hf : Surj r f) {x : H X M d} (h : Generated X r M d x) :
    ∃ y,pull f M d y = x := by
  induction h with
  | input x h => exact hf ℤ _ _ _ h x
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ h h' => obtain ⟨a,ha⟩ := h;obtain ⟨b,hb⟩ := h';exact ⟨a+b,by rw [map_add,ha,hb]⟩
  | neg _ h => obtain ⟨a,ha⟩ := h;exact ⟨-a,by rw [map_neg,ha]⟩
  | mul μ e _ _ h h' =>
    obtain ⟨a,ha⟩ := h;obtain ⟨b,hb⟩ := h';exact ⟨cup μ e a b,by rw [natural_cup,ha,hb]⟩

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
/-- Corollary 24 in the graded subalgebra formulation. -/
theorem generated_bound (hn : 2 ≤ Fintype.card V) {x : H K.Realization M d}
    (hx : Generated K.Realization r M d x) (h : x ≠ 0) : Estimates r d (Fintype.card V) := by
  obtain ⟨Z,j,_,_,hj⟩ := cohomology_surj K (r := r) hn
  obtain ⟨w,hw⟩ := hx.lift hj
  refine estimates hn (not_lt.mp (fun hh => ?_))
  have := vanishes Z M hh
  apply h;rw [←hw,Subsingleton.elim w 0,map_zero]

def multiplication (R : Type) [CommRing R] : ModuleCat.of ℤ R ⊗ ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ R :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul ℤ R))

/-- The integer module underlying a commutative ring has its usual multiplication
as a bilinear coefficient pairing. -/
theorem Generated.ring_mul {R : Type} [CommRing R] {x : H X (ModuleCat.of ℤ R) p} {y : H X (ModuleCat.of ℤ R) q}
    (hx : Generated X r _ p x) (hy : Generated X r _ q y) : Generated X r _ (p+q) (cup (multiplication R) rfl x y) :=
  hx.mul (multiplication R) rfl hy

theorem pull_ne {S : Type} [CommRing S] {M : ModuleCat.{0} S} (e : ContinuousMap.HomotopyEquiv X Y) {x : H Y M d} (h : x ≠ 0) : pull e.toFun M d x ≠ 0 := by
  intro he
  have hg := pull_comp e.invFun e.toFun M d x
  rw [he,map_zero,pull_homotopic e.right_inv] at hg
  apply h
  simpa [pull] using hg

theorem homotopy_generated_bound (hn : 2 ≤ Fintype.card V) (e : ContinuousMap.HomotopyEquiv K.Realization X)
    {x : H X M d} (hx : Generated X r M d x) (h : x ≠ 0) : Estimates r d (Fintype.card V) :=
  generated_bound K hn (hx.map e.toFun) (pull_ne e h)
end TopologicalFLM.Postnikov
