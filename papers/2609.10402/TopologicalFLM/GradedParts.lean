module

public import TopologicalFLM.SkeletalRestriction

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open CategoryTheory
variable {F : Type} [Field F]

/-- Degreewise data in a graded multiplication table. The unit laws and
associativity are unnecessary for the closure and transport algorithms. -/
structure Table (F : Type) [Field F] where
  M : ℕ → ModuleCat.{0} F
  one : M 0
  mul : ∀ d a b, M a →ₗ[F] M b →ₗ[F] M d

def previous (k : ℕ) := max 1 (k-1)
namespace Table
variable (A : Table F) (r : ℕ)
/-- The first layer is the unital subalgebra generated in degrees 1 through r.
In positive degrees, layer k ≥ 2 is the kth power of the positive degree
part. A product in the first layer uses two first-layer factors. -/
inductive Part : (k d : ℕ) → A.M d → Prop
  | unit : Part 1 0 A.one
  | low {d} (h : 0 < d ∧ d ≤ r) (x : A.M d) : Part 1 d x
  | zero {k d} : Part k d 0
  | add {k d x y} : Part k d x → Part k d y → Part k d (x+y)
  | smul {k d x} (t : F) : Part k d x → Part k d (t • x)
  | mul {k d a b x y} (hk : 1 ≤ k) (h : 0 < a ∧ 0 < b ∧ a+b=d) :
      Part (previous k) a x → Part 1 b y → Part k d (A.mul d a b x y)

def space (r k d : ℕ) : Submodule F (A.M d) where
  carrier := {x | A.Part r k d x}
  add_mem' := Part.add
  zero_mem' := Part.zero
  smul_mem' := fun t _ h => Part.smul t h
variable {A r} {k d : ℕ} {x : A.M d}
theorem Part.first (hx : A.Part r k d x) : A.Part r 1 d x := by
  induction hx with
  | unit => exact .unit
  | low h x => exact .low h x
  | zero => exact .zero
  | add _ _ h j => exact .add h j
  | smul t _ h => exact .smul t h
  | mul _ h _ _ i j => exact .mul le_rfl h i j

theorem Part.length_le (hx : A.Part r k d x) (hd : 0 < d) (h : x ≠ 0) : k ≤ d := by
  induction hx with
  | unit => omega
  | low h _ => omega
  | zero => contradiction
  | @add _ _ a b _ _ i j =>
    by_cases e : a = 0
    · exact j hd (by simpa [e] using h)
    exact i hd e
  | smul _ _ i => exact i hd (fun e => by simp [e] at h)
  | mul _ hs _ _ i _ =>
    have hk := i hs.1 (fun e => by simp [e] at h)
    unfold previous at hk
    omega
def Truncates (A : Table F) (r D : ℕ) := ∀ d,D < d → ∀ x,A.Part r 1 d x → x = 0
def Nonvanishing (A : Table F) (r k : ℕ) := ∃ d,0 < d ∧ ∃ x,A.Part r k d x ∧ x ≠ 0
theorem maxLength {D} (h : A.Truncates r D) (hk : A.Nonvanishing r k) : k ≤ D := by
  obtain ⟨d,hd,x,hx,he⟩ := hk
  exact (hx.length_le hd he).trans (le_of_not_gt (fun e => he (h d e x hx.first)))

structure Hom (A B : Table F) where
  f : ∀ d,A.M d →ₗ[F] B.M d
  unit : f 0 A.one = B.one
  mul : ∀ d a b (x : A.M a) (y : A.M b), f d (A.mul d a b x y) = B.mul d a b (f a x) (f b y)
variable {B : Table F} (u : Hom A B)
theorem Hom.map (hx : A.Part r k d x) : B.Part r k d (u.f d x) := by
  induction hx with
  | unit => rw [u.unit];exact .unit
  | low h _ => exact .low h _
  | zero => rw [map_zero];exact .zero
  | add _ _ h j => rw [map_add];exact .add h j
  | smul t _ h => rw [map_smul];exact .smul t h
  | mul hk h _ _ i j => rw [u.mul];exact .mul hk h i j

theorem Hom.lift (h : ∀ d,d ≤ r → Function.Surjective (u.f d)) {y : B.M d} (hy : B.Part r k d y) :
    ∃ x,A.Part r k d x ∧ u.f d x = y := by
  induction hy with
  | unit => exact ⟨_,.unit,u.unit⟩
  | low b y => obtain ⟨x,hx⟩ := h _ b.2 y;exact ⟨x,.low b x,hx⟩
  | zero => exact ⟨0,.zero,map_zero _⟩
  | add _ _ i j =>
    obtain ⟨a,ha,ea⟩ := i;obtain ⟨b,hb,eb⟩ := j
    exact ⟨_,.add ha hb,by rw [map_add,ea,eb]⟩
  | smul t _ j => obtain ⟨b,hb,eb⟩ := j;exact ⟨_,.smul t hb,by rw [map_smul,eb]⟩
  | mul hk hs _ _ i j =>
    obtain ⟨a,ha,ea⟩ := i;obtain ⟨b,hb,eb⟩ := j
    exact ⟨_,.mul hk hs ha hb,by rw [u.mul,ea,eb]⟩

def Hom.induced (r k d) : A.space r k d →ₗ[F] B.space r k d :=
  (u.f d).restrict (fun _ hx => u.map hx)
theorem Hom.iso {D} (h : A.Truncates r D) (hr : r ≤ D)
    (hb : ∀ d,d ≤ D → Function.Bijective (u.f d)) :
    Function.Bijective (u.induced r k d) := by
  refine ⟨fun a b he => Subtype.ext ?_,fun y => ?_⟩
  · by_cases hd : d ≤ D
    · exact (hb d hd).1 (congrArg Subtype.val he)
    exact (h d (by omega) _ (Part.first a.2)).trans (h d (by omega) _ (Part.first b.2)).symm
  obtain ⟨x,hx,he⟩ := u.lift (fun e he => (hb e (he.trans hr)).2) y.2
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩
end Table
end TopologicalFLM.Algorithms
