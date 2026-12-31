import RandomThresholds.LocalGlobalDrawnDisk

/-! The combinatorial triangles in one redundant-loop attachment. Each top
rim vertex and apex is private to this attachment. The bottom vertex word
may have repetitions; only consecutive positions must be distinct. This
module counts the actual three families of cylinder/fan triangles, not
just their positions. -/

namespace RandomThresholds.LocalGlobal

open Finset TopComb

variable {ι : Type*} [DecidableEq ι]

inductive CapVertex (ι : Type*) (b : ℕ) where
  | bottom : ι → CapVertex ι b
  | rim : Fin (b+3) → CapVertex ι b
  | apex : CapVertex ι b
  deriving DecidableEq

variable {K : AbstractSimplicialComplex ι} {b : ℕ} (γ : DrawnCircle K b)

abbrev CapRecord (b : ℕ) := Fin 3 × Fin (b+3)

private theorem fin_ne_next {b : ℕ} (i : Fin (b+3)) : i ≠ i+1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add_one] at hv
  by_cases hlast : i = Fin.last (b+2)
  · simp [hlast, Fin.val_last] at hv
  · simp [hlast] at hv

private theorem two_next_not_same {b : ℕ} (i j : Fin (b+3))
    (hi : i = j+1) (hj : j = i+1) : False := by
  have h1 := congrArg Fin.val hi
  have h2 := congrArg Fin.val hj
  rw [Fin.val_add_one] at h1 h2
  by_cases hilast : i = Fin.last (b+2) <;> by_cases hjlast : j = Fin.last (b+2)
  · simp [hilast,hjlast,Fin.val_last] at h1 h2
  · simp only [hilast,hjlast,ite_true,ite_false,Fin.val_last] at h1 h2
    omega
  · simp only [hilast,hjlast,ite_true,ite_false,Fin.val_last] at h1 h2
    omega
  · simp [hilast,hjlast] at h1 h2
    omega

/-- The three triangles for each cyclic boundary position, as in the
mapping cylinder and fan cap construction. -/
def capTriangle (r : CapRecord b) : Finset (CapVertex ι b) :=
  if r.1 = 0 then { .rim r.2, .rim (r.2+1), .bottom (γ.vertex r.2) }
  else if r.1 = 1 then { .rim (r.2+1), .bottom (γ.vertex r.2), .bottom (γ.vertex (r.2+1)) }
  else { .apex, .rim r.2, .rim (r.2+1) }

theorem cycle_pair_inj : Function.Injective (fun i : Fin (b+3) => ({i,i+1} : Finset (Fin (b+3)))) := by
  intro i j h
  change ({i,i+1}:Finset (Fin (b+3))) = {j,j+1} at h
  have hi : i ∈ ({j,j+1}:Finset (Fin (b+3))) := by rw [← h]; exact mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | hi
  · rfl
  · have hj : j ∈ ({i,i+1}:Finset (Fin (b+3))) := by rw [h]; exact mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with hj | hj
    · exact hj.symm
    · exact False.elim (two_next_not_same i j hi hj)

theorem capTriangle_card (r : CapRecord b) : (capTriangle γ r).card = 3 := by
  rcases r with ⟨k,i⟩
  have hi := fin_ne_next i
  fin_cases k <;> simp [capTriangle, hi, γ.nondegenerate_edge]

/-- Reading off the top rim indices from a triangle. -/
def rimIndices (s : Finset (CapVertex ι b)) : Finset (Fin (b+3)) :=
  univ.filter fun i => CapVertex.rim i ∈ s

theorem rimIndices_first (i : Fin (b+3)) :
    rimIndices (capTriangle γ (0,i)) = {i,i+1} := by
  ext j
  simp [rimIndices, capTriangle]

theorem rimIndices_second (i : Fin (b+3)) :
    rimIndices (capTriangle γ (1,i)) = {i+1} := by
  ext j
  simp [rimIndices,capTriangle]

theorem rimIndices_third (i : Fin (b+3)) :
    rimIndices (capTriangle γ (2,i)) = {i,i+1} := by
  ext j
  simp [rimIndices,capTriangle]

/-- Even when the bottom word repeats vertices, there are no repeated
triangles among the records. -/
theorem capTriangle_injective : Function.Injective (capTriangle γ) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  have hr := congrArg (rimIndices (ι:=ι)) h
  have ha := congrArg (fun s => CapVertex.apex (ι:=ι) (b:=b) ∈ s) h
  have hi : ({i,i+1}:Finset (Fin (b+3))).card = 2 :=
    card_pair (fin_ne_next i)
  have hj : ({j,j+1}:Finset (Fin (b+3))).card = 2 :=
    card_pair (fin_ne_next j)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
  · simp only [rimIndices_first] at hr
    exact congrArg (Prod.mk 0) (cycle_pair_inj hr)
  · simp only [rimIndices_first,rimIndices_second] at hr
    rw [hr,card_singleton] at hi
    contradiction
  · simp [capTriangle] at ha
  · simp only [rimIndices_second,rimIndices_first] at hr
    rw [← hr,card_singleton] at hj
    contradiction
  · simp only [rimIndices_second, singleton_inj] at hr
    exact congrArg (Prod.mk 1) (add_right_cancel hr)
  · simp [capTriangle] at ha
  · simp [capTriangle] at ha
  · simp [capTriangle] at ha
  · simp only [rimIndices_third] at hr
    exact congrArg (Prod.mk 2) (cycle_pair_inj hr)

/-- Exactly 3 times the boundary length nondegenerate triangles are added. -/
theorem capTriangle_count : (univ.image (capTriangle γ)).card = 3*(b+3) := by
  rw [card_image_of_injective _ (capTriangle_injective γ), card_univ, Fintype.card_prod]
  simp

/-- All actual simplicial generators in the enlarged complex. -/
def capGenerator (s : Finset (CapVertex ι b)) : Prop :=
  (∃ τ ∈ K, s = τ.image CapVertex.bottom) ∨ ∃ r, s = capTriangle γ r

/-- One honest simplicial attachment, with the original complex included
and with all private rim vertices and the fan apex. -/
def capComplex : AbstractSimplicialComplex (CapVertex ι b) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {s | capGenerator γ s} (by
    intro v
    cases v with
    | bottom x =>
      exact ⟨{CapVertex.bottom x}, Or.inl ⟨{x}, K.singleton_mem x, by simp⟩, mem_singleton_self _⟩
    | rim i => exact ⟨capTriangle γ (0,i), Or.inr ⟨(0,i),rfl⟩, by simp [capTriangle]⟩
    | apex => exact ⟨capTriangle γ (2,0), Or.inr ⟨(2,0),rfl⟩, by simp [capTriangle]⟩)

theorem capTriangle_mem (r : CapRecord b) : capTriangle γ r ∈ capComplex γ := by
  apply TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem
  · exact Or.inr ⟨r,rfl⟩
  · exact card_pos.mp (by rw [capTriangle_card]; decide)

theorem base_simplicial : IsSimplicialVertexMap K (capComplex γ) CapVertex.bottom := by
  intro σ hσ
  have hn : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  refine ⟨σ.image CapVertex.bottom, ?_, ?_⟩
  · apply TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem
    · exact Or.inl ⟨σ,hσ,rfl⟩
    · exact hn.image _
  · exact fun a ha => mem_image_of_mem _ ha


open AbstractSimplicialComplex

/-- Any two vertices of a cap triangle determine an actual edge. -/
theorem capEdge (r : CapRecord b) {x y : CapVertex ι b}
    (hx : x ∈ capTriangle γ r) (hy : y ∈ capTriangle γ r) :
    (capComplex γ).IsEdge x y :=
  ((capComplex γ).isEdge_iff).mpr ⟨_, capTriangle_mem γ r, hx, hy⟩

private theorem cylOne (i : Fin (b+3)) : (capComplex γ).IsTriangle
    (.bottom (γ.vertex i)) (.rim i) (.rim (i+1)) := by
  refine ((capComplex γ).isTriangle_iff).mpr ⟨_,capTriangle_mem γ (0,i),?_,?_,?_⟩ <;> simp [capTriangle]

private theorem cylTwo (i : Fin (b+3)) : (capComplex γ).IsTriangle
    (.bottom (γ.vertex i)) (.bottom (γ.vertex (i+1))) (.rim (i+1)) := by
  refine ((capComplex γ).isTriangle_iff).mpr ⟨_,capTriangle_mem γ (1,i),?_,?_,?_⟩ <;> simp [capTriangle]

private theorem fan (i : Fin (b+3)) : (capComplex γ).IsTriangle
    (.rim i) (.rim (i+1)) .apex := by
  refine ((capComplex γ).isTriangle_iff).mpr ⟨_,capTriangle_mem γ (2,i),?_,?_,?_⟩ <;> simp [capTriangle]

/-- The actual oriented bottom edge of the attachment. -/
theorem bottomEdge (i : Fin (b+3)) : (capComplex γ).IsEdge
    (.bottom (γ.vertex i)) (.bottom (γ.vertex (i+1))) :=
  capEdge γ (1,i) (by simp [capTriangle]) (by simp [capTriangle])

private theorem bottomRim (i : Fin (b+3)) : (capComplex γ).IsEdge
    (.bottom (γ.vertex i)) (.rim i) :=
  capEdge γ (0,i) (by simp [capTriangle]) (by simp [capTriangle])

private theorem rimApex (i : Fin (b+3)) : (capComplex γ).IsEdge (.rim i) .apex :=
  capEdge γ (2,i) (by simp [capTriangle]) (by simp [capTriangle])

private theorem rimRim (i : Fin (b+3)) : (capComplex γ).IsEdge (.rim i) (.rim (i+1)) :=
  capEdge γ (2,i) (by simp [capTriangle]) (by simp [capTriangle])

private theorem bottomNextRim (i : Fin (b+3)) : (capComplex γ).IsEdge
    (.bottom (γ.vertex i)) (.rim (i+1)) :=
  capEdge γ (0,i) (by simp [capTriangle]) (by simp [capTriangle])

/-- The two-edge class from the i-th bottom boundary position to the apex. -/
noncomputable def spoke (i : Fin (b+3)) : (capComplex γ).EdgePathClass
    (.bottom (γ.vertex i)) .apex :=
  (EdgePathClass.ofEdge (bottomRim γ i)).comp (EdgePathClass.ofEdge (rimApex γ i))

/-- Three explicit triangle relations identify each bottom edge with the
corresponding change of spokes. -/
theorem edge_comp_spoke (i : Fin (b+3)) :
    (EdgePathClass.ofEdge (bottomEdge γ i)).comp (spoke γ (i+1)) = spoke γ i := by
  unfold spoke
  rw [← EdgePathClass.comp_assoc,
    EdgePathClass.ofEdge_comp_ofEdge (bottomEdge γ i) (bottomRim γ (i+1))
      (bottomNextRim γ i) (cylTwo γ i),
    ← EdgePathClass.ofEdge_comp_ofEdge (bottomRim γ i) (rimRim γ i)
      (bottomNextRim γ i) (cylOne γ i),
    EdgePathClass.comp_assoc,
    EdgePathClass.ofEdge_comp_ofEdge (rimRim γ i) (rimApex γ (i+1))
      (rimApex γ i) (fan γ i)]

def advance (i : Fin (b+3)) : ℕ → Fin (b+3)
  | 0 => i
  | k+1 => advance (i+1) k

theorem advance_eq (i : Fin (b+3)) (k : ℕ) : advance i k = i + Fin.ofNat (b+3) k := by
  induction k generalizing i with
  | zero => simp [advance,Fin.ofNat_eq_cast]
  | succ k ih =>
    simp [advance, ih, Fin.ofNat_eq_cast, add_left_comm, add_comm]
    apply Fin.ext
    rw [Fin.val_add, Fin.val_natCast, Fin.val_one, Fin.val_natCast, Nat.mod_add_mod]

theorem advance_cycle (i : Fin (b+3)) : advance i (b+3) = i := by
  rw [advance_eq, Fin.ofNat_eq_cast, Fin.natCast_self,add_zero]

/-- The actual boundary edge walk of the cap, starting at a specified rim
index and traversing k steps. -/
def bottomWalk (i : Fin (b+3)) : (k : ℕ) →
    (capComplex γ).EdgePath (.bottom (γ.vertex i)) (.bottom (γ.vertex (advance i k)))
  | 0 => .nil
  | k+1 => .cons (bottomEdge γ i) (bottomWalk (i+1) k)

theorem bottomWalk_spoke (i : Fin (b+3)) (k : ℕ) :
    (EdgePathClass.mk (bottomWalk γ i k)).comp (spoke γ (advance i k)) = spoke γ i := by
  induction k generalizing i with
  | zero => exact EdgePathClass.id_comp _
  | succ k ih =>
    change (EdgePathClass.mk (EdgePath.cons (bottomEdge γ i) (bottomWalk γ (i+1) k))).comp
      (spoke γ (advance (i+1) k)) = spoke γ i
    rw [EdgePathClass.mk_cons,EdgePathClass.comp_assoc,ih,edge_comp_spoke]

private theorem null_of_spoke_eq (i j : Fin (b+3)) (hji : j = i)
    (p : (capComplex γ).EdgePath (.bottom (γ.vertex i)) (.bottom (γ.vertex j)))
    (ht : (EdgePathClass.mk p).comp (spoke γ j) = spoke γ i) :
    EdgePathClass.mk (cast (congrArg (fun k => (capComplex γ).EdgePath
      (.bottom (γ.vertex i)) (.bottom (γ.vertex k))) hji) p) =
      EdgePathClass.id (CapVertex.bottom (γ.vertex i)) := by
  subst j
  simp only [cast_eq]
  have h := congrArg (fun q => q.comp (spoke γ i).inv) ht
  rw [EdgePathClass.comp_assoc,EdgePathClass.comp_inv,EdgePathClass.comp_id] at h
  exact h

/-- The completed bottom boundary is genuinely null in the edge-path
group of the cap complex, and not merely a mod-two boundary. -/
theorem bottomCycle_null (i : Fin (b+3)) :
    EdgePathClass.mk (cast (congrArg (fun k => (capComplex γ).EdgePath
      (.bottom (γ.vertex i)) (.bottom (γ.vertex k))) (advance_cycle i))
      (bottomWalk γ i (b+3))) = EdgePathClass.id (CapVertex.bottom (γ.vertex i)) :=
  null_of_spoke_eq γ i (advance i (b+3)) (advance_cycle i) _ (bottomWalk_spoke γ i (b+3))

end RandomThresholds.LocalGlobal
