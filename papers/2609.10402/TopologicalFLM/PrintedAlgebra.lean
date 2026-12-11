module

public import TopologicalFLM.FaithfulOutput
public import TopologicalFLM.OriginalTable
public import TopologicalFLM.BinaryAlgorithms
public import TopologicalFLM.BinaryRoutines

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Module
variable {F : Type} [Wire F] (t : LinearKit F)
/-- No oracle in this accessor. Read a vector of coefficients
directly from the four indices of the printed table. -/
def printed (z : Output F) (a b i j : ℕ) := item (item (item (item z.2.1 a) b) i) j

theorem item_at {A B : Type} (s : List A) (f : A → List B) (i : Fin s.length) :
    item (s.map f) i.val = f (s.get i) := by
  unfold item
  rw [List.headD_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_drop]
  simp

theorem printed_eq (x : Output F) (h : x.2.1=constants t x.1) (a b)
    (i : Slot x.1.2.grid a) (j : Slot x.1.2.grid b) :
    printed x a b i.val j.val = List.ofFn ((t.ops x.1.1).entry x.1.2.grid a b (getCol _ i) (getCol _ j)) := by
  have ha := slot_degree a i;have hb := slot_degree b j
  rw [printed,h,constants,matrix,item_map,ite_eq_left ha,item_map,ite_eq_left hb]
  unfold fetch
  rw [item_at,item_at];rfl

variable [Field F] {V : Type} [Fintype V] {K : AbstractSimplicialComplex V} {u : HF F K.Realization 0} {r : ℕ}
/-- Specification on K itself. The coefficients for multiplication are
read from the output tape, independently of the working data. -/
def Realizes (A : Table F) (r : ℕ) (z : Output F) :=
  Maximum (A.Nonvanishing r) z.2.2 ∧
  ∃ b : BasisFamily A r z.1.2.grid,∀ a d (i : Slot z.1.2.grid a) (j : Slot z.1.2.grid d),
    let s := printed z a d i.val j.val
    s.length = (get z.1.2.grid 1 (a+d)).length ∧
    ∑ l : Slot z.1.2.grid (a+d),s.getD l.val 0 • (b (a+d) l).val =
      A.mul (a+d) a d (b a i).val (b d j).val

theorem printed_correct (hu : UnitInput K u) {x : Output F} (h : CorrectRing t u r x) :
    Realizes (coho u) r x := by
  obtain ⟨hp,hc,hl⟩ := h
  obtain ⟨w,b,hb,hp'⟩ := hp.original hu.unital
  refine ⟨hl ▸ hp.2.2,b,fun a d i j => ?_⟩
  dsimp only
  rw [printed_eq t x hc a d i j]
  refine ⟨List.length_ofFn,?_⟩
  simpa [List.getD_eq_getElem?_getD] using hp' a d i j

/-- If the ring is generated in the prescribed degrees, the same
output presents its entire multiplication, with a basis of the full
ambient cohomology group in each degree. -/
def Full (A : Table F) (r : ℕ) := ∀ d,A.space r 1 d = ⊤
omit [Wire F] in
theorem entire_power {A : Table F} {r s} (hr : Full A r) (hs : Full A s) (k d : ℕ) :
    A.space r k d = A.space s k d := by
  have inc {r s} (hs : Full A s) (k d : ℕ) : A.space r k d ≤ A.space s k d := by
    intro x hx
    change A.Part r k d x at hx
    change A.Part s k d x
    induction hx with
    | unit => exact .unit
    | low => exact (show _ ∈ A.space s 1 _ by rw [hs];trivial)
    | zero => exact .zero
    | add _ _ h j => exact .add h j
    | smul _ _ h => exact .smul _ h
    | mul h j _ _ i k => exact .mul h j i k
  exact le_antisymm (inc hs ..) (inc hr ..)

def Whole (A : Table F) (z : Output F) :=
  ∃ b : ∀ d,Basis (Slot z.1.2.grid d) F (A.M d),
    ∀ a d (i : Slot z.1.2.grid a) (j : Slot z.1.2.grid d),
      ∑ l : Slot z.1.2.grid (a+d),(printed z a d i.val j.val).getD l.val 0 • b (a+d) l =
        A.mul (a+d) a d (b a i) (b d j)
omit [Wire F] in
theorem Realizes.whole {A : Table F} {z : Output F} (h : Realizes A r z) (hg : Full A r) : Whole A z := by
  obtain ⟨_,b,h⟩ := h
  have hs (d) : Function.Bijective (A.space r 1 d).subtype :=
    ⟨Subtype.val_injective,fun x => ⟨⟨x,by rw [hg];trivial⟩,rfl⟩⟩
  let v (d) := LinearEquiv.ofBijective (A.space r 1 d).subtype (hs d)
  let u d := (b d).map (v d)
  have he d i : u d i = (b d i).val := by rw [show u d i=v d (b d i) by simp [u]];rfl
  exact ⟨u,fun a d i j => by simp only [he];exact (h a d i j).2⟩

variable [Fintype F]
/-- Theorem 29(2) with explicit output on the original complex. -/
theorem ring_output_bits (c : ClassicalRing F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ BitQuasi (coeff r) (facetRing c.toLinearKit r) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ u,UnitInput K u → ∀ (e : V → Label),Function.Injective e →
    ∀ fs,Presents K fs →
      let z := facetRing c.toLinearKit r (ringInput e fs)
      CorrectRing c.toLinearKit u r z ∧ Realizes (coho u) r z ∧ (Full (coho u) r → Whole (coho u) z) := by
  obtain ⟨h,j⟩ := ring_bits c r hr
  refine ⟨output_faithful c.toLinearKit,h,?_⟩
  intro V _ _ K hn u hu e he fs hp
  have ht := j hn u hu e he fs hp
  have hh := printed_correct c.toLinearKit hu ht
  exact ⟨ht,hh,hh.whole⟩
end TopologicalFLM.Algorithms.TapeMachine
