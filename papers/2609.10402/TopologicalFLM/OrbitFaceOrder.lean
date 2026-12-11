module

public import TopologicalFLM.SimplicialSheetClass
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.FaceOrder
open TopComb

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}

abbrev rank (s : V → V) (v : V) := min v (s v)

theorem rank_flip (t : Involution K) (v : V) : rank t.s (t.s v) = rank t.s v := by
  simp [rank,t.ss v,min_comm]

theorem rank_inj (t : Involution K) {a : Finset V} (ha : a ∈ K) {v w : V}
    (hv : v ∈ a) (hw : w ∈ a) (h : rank t.s v = rank t.s w) : v = w := by
  rcases le_total v (t.s v) with h₁ | h₁ <;> rcases le_total w (t.s w) with h₂ | h₂
  · simpa only [rank,min_eq_left h₁,min_eq_left h₂] using h
  · have e : v = t.s w := by simpa only [rank,min_eq_left h₁,min_eq_right h₂] using h
    exact (t.noPair a ha w hw (e ▸ hv)).elim
  · have e : t.s v = w := by simpa only [rank,min_eq_right h₁,min_eq_left h₂] using h
    exact (t.noPair a ha v hv (e ▸ hw)).elim
  · exact t.s.injective (by simpa only [rank,min_eq_right h₁,min_eq_right h₂] using h)

theorem length (s : V → V) (a : Finset V) : (ordered s a).length = a.card := by simp [ordered]

theorem mem (s : V → V) (a : Finset V) (v : V) : v ∈ ordered s a ↔ v ∈ a := by simp [ordered]

theorem nodup (s : V → V) (a : Finset V) : (ordered s a).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.sort_nodup _ _)

theorem sorted (s : V → V) (a : Finset V) :
    (ordered s a).Pairwise (fun v w => rank s v ≤ rank s w) := by
  unfold ordered
  have h := List.pairwise_mergeSort (le := fun v w : V => decide (rank s v ≤ rank s w))
    (fun x y z => by simpa only [decide_eq_true_eq] using (le_trans (α := V) (a := rank s x) (b := rank s y) (c := rank s z)))
    (fun x y => by simpa using le_total (rank s x) (rank s y)) (a.sort (· ≤ ·))
  simpa only [decide_eq_true_eq] using h

/-- The tuple enumerating the face in the program's order by vertex orbits. -/
def vertex (s : V → V) (a : Finset V) {m : ℕ} (h : a.card = m) (i : Fin m) : V :=
  (ordered s a).get (i.cast ((length s a).trans h).symm)

theorem list_vertex (s : V → V) (a : Finset V) {m : ℕ} (h : a.card = m) :
    List.ofFn (vertex s a h) = ordered s a := by
  unfold vertex
  rw [← List.ofFn_congr ((length s a).trans h) (ordered s a).get, List.ofFn_get]

theorem mem_iff (s : V → V) (a : Finset V) {m : ℕ} (h : a.card = m) (v : V) :
    v ∈ a ↔ ∃ i, vertex s a h i = v := by
  rw [← mem s a v,← list_vertex s a h,List.mem_ofFn]

theorem image_univ (s : V → V) (a : Finset V) {m : ℕ} (h : a.card = m) :
    Finset.univ.image (vertex s a h) = a := by
  ext v
  rw [mem_iff s a h v]
  simp

theorem strict (t : Involution K) {a : Finset V} (ha : a ∈ K) {m : ℕ} (h : a.card = m) :
    StrictMono (fun i => rank t.s (vertex t.s a h i)) := by
  have hn := nodup t.s a
  have hs := sorted t.s a
  rw [← list_vertex t.s a h] at hn hs
  intro i j hij
  have hle := List.pairwise_ofFn.mp hs hij
  apply lt_of_le_of_ne hle
  intro eq
  have eqv := rank_inj t ha ((mem_iff _ _ h _).2 ⟨i,rfl⟩) ((mem_iff _ _ h _).2 ⟨j,rfl⟩) eq
  exact (List.nodup_ofFn.mp hn).ne hij.ne eqv

theorem unique (t : Involution K) {a : Finset V} (ha : a ∈ K) {m : ℕ} (h : a.card = m)
    (v : Fin m → V) (hm : ∀ x, x ∈ a ↔ ∃ i, v i = x)
    (hs : StrictMono (fun i => rank t.s (v i))) : v = vertex t.s a h := by
  apply List.ofFn_inj.mp
  rw [list_vertex]
  have inside (x : V) : x ∈ List.ofFn v ↔ x ∈ a := (List.mem_ofFn.trans (hm x).symm)
  have inj : Function.Injective v := fun i j he => hs.injective (congrArg (rank t.s) he)
  apply List.Perm.eq_of_pairwise (le := fun x y => rank t.s x ≤ rank t.s y)
    (fun x y hx hy hxy hyx => rank_inj t ha ((inside x).1 hx) ((mem _ _ _).1 hy) (le_antisymm hxy hyx))
    (List.pairwise_ofFn.mpr (fun _ _ he => (hs he).le)) (sorted _ _)
  exact (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr inj) (nodup _ _)).mpr
    (fun x => (inside x).trans (mem _ _ _).symm)

theorem vertex_flip (t : Involution K) {a : Finset V} (ha : a ∈ K) {m : ℕ} (h : a.card = m)
    (h' : (a.image t.s).card = m) :
    (fun i => t.s (vertex t.s a h i)) = vertex t.s (a.image t.s) h' := by
  apply unique t (t.simplicial a ha)
  · intro x
    simp only [Finset.mem_image,mem_iff t.s a h]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  · simpa only [rank_flip] using strict t ha h

theorem vertex_delete (t : Involution K) {a : Finset V} (ha : a ∈ K) {n : ℕ} (h : a.card = n+2)
    (i : Fin (n+2)) (h' : (a.erase (vertex t.s a h i)).card = n+1) :
    (fun j => vertex t.s a h (i.succAbove j)) = vertex t.s (a.erase (vertex t.s a h i)) h' := by
  have hi (j : Fin (n+2)) := (mem_iff t.s a h _).2 ⟨j,rfl⟩
  have hs := strict t ha h
  have inj : Function.Injective (vertex t.s a h) := fun x y hv => hs.injective (congrArg (rank t.s) hv)
  have he : a.erase (vertex t.s a h i) ∈ K :=
    K.isRelLowerSet_faces.mem_of_le ha (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))
  apply unique t he
  · intro x
    simp only [Finset.mem_erase,mem_iff t.s a h]
    constructor
    · rintro ⟨hn,j,rfl⟩
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => hn (congrArg _ e))
      exact ⟨k,congrArg _ hk⟩
    · rintro ⟨k,rfl⟩
      exact ⟨fun eq => i.succAbove_ne k (inj eq),_,rfl⟩
  · exact hs.comp i.strictMono_succAbove

end TopologicalFLM.Algorithms.Sheets.FaceOrder
