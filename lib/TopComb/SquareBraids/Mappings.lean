module

public import TopComb.SquareBraids.Words

/-!
# Naturality and descent of the change of generators

Both substitutions descend to homomorphisms of the corresponding
finite presentations. Only the values in the specified interval of
generator indices enter the naturality statements.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

variable {B : Type*} [Group B] (f : A →* B) {u : ℕ → B}
    (hf : ∀ i, 1 ≤ i → i ≤ m → f (g i) = u i)

include hf in
theorem map_delta (hj : j < m) : f (delta g j) = delta u j := by
  rw [delta,delta,map_mul,map_inv,hf (j+1) (by omega) hj,pre,pre]
  split
  · rw [hf j (by omega) hj.le]
  rw [map_one]

include hf in
theorem map_decode (hi : 1 ≤ i) (hm : i ≤ m) :
    f (decode φ g i) = decode φ u i := by
  unfold decode
  split
  · exact hf i hi hm
  split
  · rw [map_mul,map_mul,map_inv,map_delta f hf (by omega : i-2 < m),
      map_delta f hf (by omega : i-1 < m)]
  exact map_delta f hf (by omega)

include hf in
theorem map_encode (hi : 1 ≤ i) (hm : i ≤ m) :
    f (encode φ g i) = encode φ u i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [next,next,map_mul,pre,pre]
    congr 1
    · split
      · exact ih (by omega) (by omega)
      exact map_one _
    unfold step
    split
    · rename_i hs
      rw [map_mul,map_mul,map_inv,hf i (by have := hs.1; omega) (by omega),hf (i+1) hi hm]
    exact hf _ hi hm

/-- The named elements in the first presentation. -/
def left (φ m i : ℕ) := PresentedGroup.mk (rawWords φ m) (letter m i)

/-- The named elements in the second presentation. -/
def right (m i : ℕ) := PresentedGroup.mk (raWords m) (letter m i)

theorem left_raw : Raw φ m (left φ m) :=
  (raw_words_iff (PresentedGroup.mk _) (fun _ _ _ => rfl)).mp
    (fun _ h => PresentedGroup.one_of_mem h)

theorem right_ra : Distant m (right m) (right m) :=
  (ra_words_iff (PresentedGroup.mk _) (fun _ _ _ => rfl)).mp
    (fun _ h => PresentedGroup.one_of_mem h)

/-- The change of generators from G to H. -/
def forward (φ m : ℕ) : Gens φ m →* RightAngled m :=
  PresentedGroup.toGroup (f := fun j : Index m => encode φ (right m) j.val)
    ((raw_words_iff _ (fun _ => lift_letter _)).mpr (proposition71.mpr right_ra))

/-- The substitution by differences from H to G. -/
def backward (φ m : ℕ) : RightAngled m →* Gens φ m :=
  PresentedGroup.toGroup (f := fun j : Index m => decode φ (left φ m) j.val)
    ((ra_words_iff _ (fun _ => lift_letter _)).mpr
      ((Raw.distant left_raw).decode_first))

theorem forward_apply (j : ℕ) (hi : 1 ≤ j) (hm : j ≤ m) :
    forward φ m (left φ m j) = encode φ (right m) j := by
  change forward φ m (left φ m (⟨j,hi,hm⟩ : Index m).val) = _
  rw [left,letter_apply]
  exact PresentedGroup.toGroup.of _

theorem backward_apply (j : ℕ) (hi : 1 ≤ j) (hm : j ≤ m) :
    backward φ m (right m j) = decode φ (left φ m) j := by
  change backward φ m (right m (⟨j,hi,hm⟩ : Index m).val) = _
  rw [right,letter_apply]
  exact PresentedGroup.toGroup.of _

end TopComb.SquareBraids
