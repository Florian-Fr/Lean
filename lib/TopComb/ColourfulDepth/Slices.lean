module

public import TopComb.ColourfulDepth.Systems
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Slices in a suitable decomposition

Each piece has strictly fewer covered colours. A covered colour other than the distinguished
one must occur in some piece, unless the system already has at least `n²` edges
(arXiv:1402.3413, Lemma 2 and Proposition 3).
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

variable {n : ℕ} {i j a b : Fin n} {f : System n} {s : Finset (Fin n)}

/-- The number of edges as an integer. -/
def size (f : System n) : ℤ := (edges f).card

theorem size_eq (f : System n) (i : Fin n) :
    size f = ∑ b, size (slice f i b) := by
  have h (b : Fin n) : edges (slice f i b) = (edges f).filter (fun x => x i = b) := by
    ext x
    rw [mem_slice, mem_filter, mem_edges]
  have he := card_eq_sum_card_fiberwise (s := edges f) (f := fun x => x i)
    (t := univ) fun _ _ => mem_univ _
  simp only [size, h, ← Nat.cast_sum, he.symm]

theorem pos_of_covered (h : i ∈ covered f) (a : Fin n) : 1 ≤ size (slice f i a) := by
  obtain ⟨x, hx⟩ := mem_covered.mp h a
  have : (edges (slice f i a)).Nonempty := ⟨x, mem_slice.mpr hx⟩
  unfold size
  have := card_pos.mpr this
  omega

theorem size_of_const (f : System n) (i : Fin n) {z : ℤ}
    (hz : ∀ a, z ≤ size (slice f i a)) : n * z ≤ size f := by
  rw [size_eq f i]
  simpa using (sum_le_sum (s := univ) fun a _ => hz a)

theorem size_of_covered (h : i ∈ covered f) : n ≤ size f := by
  simpa using size_of_const f i (pos_of_covered h)

theorem Oct.piece_mem (ho : Oct s f) (i a b : Fin n) :
    Oct (s.erase i) (piece f i a b) :=
  (ho.remove i a).cut (notMem_erase i s) b

theorem covered_piece (f : System n) (i a b : Fin n) :
    covered (piece f i a b) ⊆ (covered f).erase i := by
  intro j hj
  have h (c : Fin n) := mem_covered.mp hj c
  have hji : j ≠ i := by
    rintro rfl
    obtain ⟨x, hx, e⟩ := h a
    have : update x j a = x := update_eq_self_iff.mpr e.symm
    exact (mem_piece.mp (mem_edges.mpr hx)).1 (congrArg f this.symm)
  refine mem_erase.mpr ⟨hji, mem_covered.mpr fun c => ?_⟩
  obtain ⟨x, hx, e⟩ := h c
  by_cases hfx : f x = 0
  · exact ⟨update x i a, fun he => (mem_piece.mp (mem_edges.mpr hx)).1 (hfx.trans he.symm),
      (update_of_ne hji _ _).trans e⟩
  exact ⟨x, hfx, e⟩

theorem Oct.big (ho : Oct s f) (hj : j ∈ covered f) (hji : j ≠ i)
    (h : ∀ b, j ∉ covered (piece f i a b)) : (n : ℤ) * n ≤ size f := by
  apply size_of_const f j
  intro c
  have part : Oct univ (slice (fun x => f (update x i a)) j c) := by
    refine Oct.part (mem_univ i) fun x y e => ?_
    simp only [slice, e j hji, e.update_eq a]
  have pieces (b : Fin n) : Oct univ (slice (piece f i a b) j c) :=
    (((ho.piece_mem i a b).reduce).cut (h b) c).mono (subset_univ _)
  have ht := part.add (Oct.sum univ (fun b _ => pieces b))
  have eq : slice (fun x => f (update x i a)) j c +
      ∑ b, slice (piece f i a b) j c = slice f j c := by
    funext x
    by_cases he : x j = c
    · simp [slice, piece, he, diff]
    simp [slice, he]
  rw [eq] at ht
  have hne : slice f j c ≠ 0 := by
    obtain ⟨x, hx⟩ := mem_covered.mp hj c
    exact fun he => (mem_edges.mp (mem_slice.mpr hx)) (congrFun he x)
  obtain ⟨_, h'⟩ := ht.nonempty hne
  exact size_of_covered h'

/-- Base edges whose umbrellas meet the piece indexed by `b`. -/
def links (f : System n) (i a b : Fin n) : Finset (Tuple n) :=
  (edges (slice f i a)).filter (fun x => piece f i a b (update x i b) ≠ 0)

theorem size_piece_le (f : System n) (i a b : Fin n) :
    size (piece f i a b) ≤ size (slice f i b) + (links f i a b).card := by
  let S := edges (piece f i a b)
  have h : S \ edges (slice f i b) ⊆ (links f i a b).image (fun x => update x i b) := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_sdiff.mp hx
    obtain ⟨hne, hb⟩ := mem_piece.mp hx
    have hf : f x = 0 := by_contra fun hg => he (mem_slice.mpr ⟨hg, hb⟩)
    have eq : update (update x i a) i b = x := by
      rw [update_idem, update_eq_self_iff, hb]
    refine mem_image.mpr ⟨update x i a, mem_filter.mpr ⟨mem_slice.mpr
      ⟨fun he => hne (hf.trans he.symm), update_self ..⟩, ?_⟩, eq⟩
    rw [eq]
    exact mem_edges.mp hx
  have hh := (card_le_card h).trans card_image_le
  have hu := card_le_card (show S ⊆ S \ edges (slice f i b) ∪ edges (slice f i b) from
    fun x hx => by by_cases e : x ∈ edges (slice f i b) <;> simp [e, hx])
  have hh' := hu.trans (card_union_le ..)
  change (S.card : ℤ) ≤ ((edges (slice f i b)).card : ℤ) + _
  omega

end TopComb.ColourfulDepth
