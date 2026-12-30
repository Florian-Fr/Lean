module

public import TopComb.ShellableCount.Polygon

/-!
# A finite alphabet for shellable spheres

The data at one facet give the parent port, a list of child ports, and the
local identifications across ridges. Two further tables indicate whether the
facet, or one of its neighbors, comes last in each of its face stars.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SphereReconstruction

namespace TopComb.ShellableCount

/-- Local data using only the common port set. -/
abbrev Symbol (d : ℕ) := Fin d × (Fin d → Bool) × (Fin d → Fin d → Fin d → Bool) ×
  (Finset (Fin d) → Bool) × (Fin d → Finset (Fin d) → Bool)

namespace Net

variable {d : ℕ} {V W : Type} (A : Net V d) (B : Net W d)

/-- Port occupied by a child in the chosen tree. -/
def ChildAt (u : V) (i : Fin d) :=
  ∃ v, v ≠ A.root ∧ A.par v = u ∧ A.port v = i

/-- Symbol attached to one facet. -/
def symbol (u : V) : Symbol d := by
  classical
  exact (A.port u, fun i => decide (A.ChildAt u i),
    fun i j k => decide (A.lab u j = A.lab (A.next u i) k),
    fun S => decide (A.High u (S.image (A.lab u))),
    fun i S => decide (A.High (A.next u i) (S.image (A.lab u))))

variable {A B} {e : V ≃ W} {u v : V} {i : Fin d}

theorem port_eq (h : A.symbol u = B.symbol (e u)) : A.port u = B.port (e u) :=
  congrArg Prod.fst h

theorem childAt_iff (h : A.symbol u = B.symbol (e u)) :
    A.ChildAt u i ↔ B.ChildAt (e u) i := by
  classical
  have he := congrArg (fun s : Symbol d => s.2.1 i) h
  simpa [symbol] using he

/-- A correspondence that preserves the equality of shared vertex labels. -/
def Agrees (A : Net V d) (B : Net W d) (e : V ≃ W) (u v : V) :=
  ∀ i j, A.lab u i = A.lab v j → B.lab (e u) i = B.lab (e v) j

theorem Agrees.symm (h : A.Agrees B e u v) : A.Agrees B e v u :=
  fun i j he => (h j i he.symm).symm

theorem agrees_of_next (h : A.symbol u = B.symbol (e u))
    (ha : A.next u i = v) (hb : B.next (e u) i = e v) : A.Agrees B e u v := by
  intro j k he
  have he' := congrArg (fun s : Symbol d => s.2.2.1 i j k) h
  simpa [symbol,ha,hb,he] using he'

theorem high_of_symbol (h : A.symbol u = B.symbol (e u)) {S : Finset (Fin d)}
    (ha : A.High u (S.image (A.lab u))) : B.High (e u) (S.image (B.lab (e u))) := by
  classical
  have he := congrArg (fun s : Symbol d => s.2.2.2.1 S) h
  simpa [symbol, ha] using he

theorem next_high_of_symbol (h : A.symbol u = B.symbol (e u)) {S : Finset (Fin d)}
    (ha : A.High (A.next u i) (S.image (A.lab u))) :
    B.High (B.next (e u) i) (S.image (B.lab (e u))) := by
  classical
  have he := congrArg (fun s : Symbol d => s.2.2.2.2 i S) h
  simpa [symbol, ha] using he

/-- Slots occupied by a subface. -/
def slots (A : Net V d) (u : V) (R : Finset ℕ) : Finset (Fin d) :=
  univ.filter fun i => A.lab u i ∈ R

theorem image_slots {R : Finset ℕ} (h : R ⊆ A.face u) :
    (A.slots u R).image (A.lab u) = R := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨i,rfl⟩ := (A.onto _ _).mp (h hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

/-- Image of a subface read from the corresponding facet of the second sphere. -/
def view (A : Net V d) (B : Net W d) (e : V ≃ W) (u : V) (R : Finset ℕ) :=
  (A.slots u R).image (B.lab (e u))

theorem Agrees.view_subset (h : A.Agrees B e u v) {R : Finset ℕ} (hv : R ⊆ A.face v) :
    A.view B e u R ⊆ A.view B e v R := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := (A.onto _ _).mp (hv hi')
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,(h i j hj.symm).symm⟩
  rwa [hj]

theorem Agrees.view_eq (h : A.Agrees B e u v) {R : Finset ℕ}
    (hu : R ⊆ A.face u) (hv : R ⊆ A.face v) : A.view B e u R = A.view B e v R :=
  Subset.antisymm (h.view_subset hv) (h.symm.view_subset hu)

end Net
end TopComb.ShellableCount
