module

public import TopComb.TriangulatedSurfaces.WordSpace

/-!
# Moves on surface words

Two words are related by `TopComb.TriangulatedSurfaces.WordEquiv` if the spaces of the polygons with
these words are homeomorphic. The following moves are cyclic permutations, inversions and new names
together with one operation: a polygon is cut along a diagonal, and the two parts are pasted along
another pair of sides.

* `TopComb.TriangulatedSurfaces.WordEquiv.square`: `x Q x P ~ x x P⁻¹ Q`.
* `TopComb.TriangulatedSurfaces.WordEquiv.conjugate`: `x Y Z x⁻¹ X ~ x Z Y x⁻¹ X`.
* `TopComb.TriangulatedSurfaces.WordEquiv.handle`:
  `x P y Q x⁻¹ R y⁻¹ S ~ x y x⁻¹ y⁻¹ S R Q P`.
* `TopComb.TriangulatedSurfaces.WordEquiv.handle_comm`,
  `TopComb.TriangulatedSurfaces.WordEquiv.square_comm`: after `x y x⁻¹ y⁻¹` or `x x` the rest of the
  word can be permuted cyclically.
* `TopComb.TriangulatedSurfaces.WordEquiv.dyck`: **Dyck's relation**
  `z z x y x⁻¹ y⁻¹ W ~ z⁻¹ z⁻¹ y⁻¹ y⁻¹ x⁻¹ x⁻¹ W⁻¹`: a handle next to a crosscap is a pair of
  crosscaps.

## References

* W. Dyck, *Beiträge zur Analysis situs*, Math. Ann. 32 (1888), 457–512.
* W. S. Massey, *Algebraic topology: an introduction*, Harcourt, Brace & World, 1967, Chapter I.
-/

@[expose] public section

open Set TopComb.Surface

namespace TopComb.TriangulatedSurfaces

/-- The spaces of two words are homeomorphic. -/
def WordEquiv (u v : List Letter) : Prop := Nonempty (WordSpace u ≃ₜ WordSpace v)

/-- The letter `a` and its inverse do not occur in the word `u`. -/
def Fresh (a : ℕ) (u : List Letter) : Prop := ∀ x ∈ u, x.1 ≠ a

/-- The inverse of a letter. -/
def Letter.inv (x : Letter) : Letter := (x.1, !x.2)

@[simp]
theorem Letter.fst_inv (x : Letter) : (Letter.inv x).1 = x.1 := rfl

@[simp]
theorem Letter.inv_inv (x : Letter) : Letter.inv (Letter.inv x) = x := by
  simp [Letter.inv]

theorem Letter.eq_or_eq_inv {x y : Letter} (h : y.1 = x.1) : y = x ∨ y = Letter.inv x := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  obtain rfl : b = a := h
  cases s <;> cases t <;> simp [Letter.inv]

section Fresh

variable {a : ℕ} {u v : List Letter} {x : Letter}

@[simp]
theorem fresh_nil : Fresh a [] := by simp [Fresh]

@[simp]
theorem fresh_cons : Fresh a (x :: u) ↔ x.1 ≠ a ∧ Fresh a u := by simp [Fresh]

@[simp]
theorem fresh_append : Fresh a (u ++ v) ↔ Fresh a u ∧ Fresh a v := by
  simp [Fresh, or_imp, forall_and]

@[simp]
theorem invWord_nil : invWord [] = [] := rfl

@[simp]
theorem invWord_cons : invWord (x :: u) = invWord u ++ [Letter.inv x] := by
  simp [invWord, Letter.inv]

@[simp]
theorem invWord_append : invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord]

@[simp]
theorem invWord_invWord : invWord (invWord u) = u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih]

@[simp]
theorem fresh_invWord : Fresh a (invWord u) ↔ Fresh a u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih, and_comm]

/-- There is a letter that does not occur in a given word. -/
theorem exists_fresh (u : List Letter) : ∃ c, Fresh c u := by
  refine ⟨(u.map Prod.fst).sum + 1, fun x hx h => ?_⟩
  have := List.single_le_sum (l := u.map Prod.fst) (fun _ _ => Nat.zero_le _) x.1
    (List.mem_map_of_mem hx)
  omega

end Fresh

namespace WordEquiv

variable {u v w : List Letter} {x y z : Letter} {P Q R S W X Y Z : List Letter}

theorem refl (u : List Letter) : WordEquiv u u := ⟨Homeomorph.refl _⟩

theorem symm (h : WordEquiv u v) : WordEquiv v u := h.map Homeomorph.symm

theorem trans (h : WordEquiv u v) (h' : WordEquiv v w) : WordEquiv u w :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

/-- Cyclic permutations. -/
theorem rotate (u v : List Letter) : WordEquiv (u ++ v) (v ++ u) :=
  nonempty_homeomorph_rotate (single u) (single v)

theorem of_rotate (u v : List Letter) {w w' : List Letter} (h : w = u ++ v) (h' : w' = v ++ u) :
    WordEquiv w w' := by
  subst h h'
  exact rotate u v

theorem inv (u : List Letter) : WordEquiv u (invWord u) :=
  nonempty_homeomorph_inv (single u) fun _ => true

/-- Exchange of the names `a` and `c`, and a new sign for the letter `c` if `s`. -/
def swapLetter (a c : ℕ) (s : Bool) (x : Letter) : Letter :=
  (Equiv.swap a c x.1, xor x.2 (s && x.1 == c))

theorem map_swapLetter_eq {a c : ℕ} {s : Bool} (ha : Fresh a u) (hc : Fresh c u) :
    u.map (swapLetter a c s) = u := by
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id u)
  have h1 := ha x hx
  have h2 := hc x hx
  have h3 : (x.1 == c) = false := by simpa using h2
  simp [swapLetter, Equiv.swap_apply_of_ne_of_ne h1 h2, h3]

theorem map_swapLetter (u : List Letter) (a c : ℕ) (s : Bool) :
    WordEquiv u (u.map (swapLetter a c s)) :=
  nonempty_homeomorph_rename (single u) (Equiv.swap a c) (fun b => s && b == c)
    fun _ _ _ _ _ _ h => (Equiv.swap a c).injective h

/-- The sign of a letter can be changed. -/
theorem flipLetter {a : ℕ} (ha : Fresh a u) : u.map (swapLetter a a true) = u :=
  map_swapLetter_eq ha ha

@[simp]
theorem swapLetter_self (a : ℕ) (s : Bool) : swapLetter a a true (a, s) = (a, !s) := by
  simp [swapLetter]

/-- Cutting and pasting: the polygon `u v` is cut along a diagonal `c`, the two parts are rotated,
and pasted along the side `a`. -/
theorem of_merge {a c : ℕ} (u₁ u₂ v₁ v₂ w w' : List Letter) (hu : u₁ ++ u₂ ≠ [])
    (hv : v₁ ++ v₂ ≠ [])
    (hcu : Fresh c (u₁ ++ u₂)) (hcv : Fresh c (v₁ ++ v₂)) (hw : w ≠ [])
    (hw' : w' ≠ []) (haw : Fresh a w) (haw' : Fresh a w') (e : Bool)
    (h₁ : u₂ ++ [(c, true)] ++ u₁ = w ++ [(a, true)])
    (h₂ : (bif e then invWord (v₂ ++ [(c, false)] ++ v₁) else v₂ ++ [(c, false)] ++ v₁) =
      w' ++ [(a, false)]) :
    WordEquiv (u₁ ++ u₂ ++ (v₁ ++ v₂)) (w ++ w') := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_merge hu hv hcu hcv
  obtain ⟨e₂⟩ := nonempty_homeomorph_merge hw hw' haw haw'
  obtain ⟨e₃⟩ := nonempty_homeomorph_rotate (pairWords u₁ v₁)
    (pairWords (u₂ ++ [(c, true)]) (v₂ ++ [(c, false)]))
  obtain ⟨e₄⟩ := nonempty_homeomorph_inv
    (pairWords (u₂ ++ [(c, true)] ++ u₁) (v₂ ++ [(c, false)] ++ v₁)) fun i => !i && e
  have h3 : (fun i => pairWords u₁ v₁ i ++
      pairWords (u₂ ++ [(c, true)]) (v₂ ++ [(c, false)]) i) =
      pairWords (u₁ ++ u₂ ++ [(c, true)]) (v₁ ++ v₂ ++ [(c, false)]) := by
    funext i
    cases i <;> simp
  have h4 : (fun i => pairWords (u₂ ++ [(c, true)]) (v₂ ++ [(c, false)]) i ++
      pairWords u₁ v₁ i) =
      pairWords (u₂ ++ [(c, true)] ++ u₁) (v₂ ++ [(c, false)] ++ v₁) := by
    funext i
    cases i <;> simp
  have h5 : (fun i => bif !i && e then
      invWord (pairWords (u₂ ++ [(c, true)] ++ u₁) (v₂ ++ [(c, false)] ++ v₁) i) else
      pairWords (u₂ ++ [(c, true)] ++ u₁) (v₂ ++ [(c, false)] ++ v₁) i) =
      pairWords (w ++ [(a, true)]) (w' ++ [(a, false)]) := by
    funext i
    cases i
    · simpa using h₂
    · simpa using h₁
  rw [h3, h4] at e₃
  rw [h5] at e₄
  exact ⟨e₁.symm.trans (e₃.trans (e₄.trans e₂))⟩

/-- Two equal letters can be made consecutive: `x Q x P ~ x x P⁻¹ Q`. -/
theorem square (hQ : Fresh x.1 Q) (hP : Fresh x.1 P) :
    WordEquiv (x :: (Q ++ x :: P)) (x :: x :: (invWord P ++ Q)) := by
  suffices h : ∀ a, Fresh a Q → Fresh a P →
      WordEquiv ((a, true) :: (Q ++ (a, true) :: P)) ((a, true) :: (a, true) :: (invWord P ++ Q)) by
    obtain ⟨a, s⟩ := x
    have h1 := h a hQ hP
    cases s
    · have h2 := (map_swapLetter _ a a true).symm.trans (h1.trans (map_swapLetter _ a a true))
      simpa [flipLetter hQ, flipLetter hP, flipLetter (fresh_invWord.2 hP)] using h2
    · exact h1
  intro a hQ hP
  obtain ⟨c, hc⟩ := exists_fresh ((a, true) :: (Q ++ P))
  simp only [fresh_cons, fresh_append] at hc
  obtain ⟨hca, hcQ, hcP⟩ := hc
  have h1 : WordEquiv ([(a, true)] ++ Q ++ (([] : List Letter) ++ (a, true) :: P))
      ((Q ++ [(c, true)]) ++ ((c, true) :: invWord P)) :=
    of_merge (a := a) (c := c) [(a, true)] Q [] ((a, true) :: P) (Q ++ [(c, true)])
      ((c, true) :: invWord P) (by simp) (by simp) (by simp [hca, hcQ]) (by simp [hca, hcP])
      (by simp) (by simp) (by simp [hQ, hca.symm]) (by simp [hP, hca.symm]) true (by simp)
      (by simp [Letter.inv])
  have h2 : WordEquiv ((Q ++ [(c, true)]) ++ ((c, true) :: invWord P))
      ((c, true) :: (c, true) :: (invWord P ++ Q)) :=
    of_rotate Q ((c, true) :: (c, true) :: invWord P) (by simp) (by simp)
  have h3 := map_swapLetter ((c, true) :: (c, true) :: (invWord P ++ Q)) a c false
  simp only [List.map_cons, List.map_append, map_swapLetter_eq hQ hcQ,
    map_swapLetter_eq (fresh_invWord.2 hP) (fresh_invWord.2 hcP)] at h3
  have h4 : swapLetter a c false (c, true) = (a, true) := by simp [swapLetter]
  rw [h4] at h3
  simpa using h1.trans (h2.trans h3)

/-- The word between `x` and `x⁻¹` can be permuted cyclically: `x Y Z x⁻¹ X ~ x Z Y x⁻¹ X`. -/
theorem conjugate (hX : Fresh x.1 X) (hY : Fresh x.1 Y) (hZ : Fresh x.1 Z) :
    WordEquiv (x :: (Y ++ (Z ++ Letter.inv x :: X))) (x :: (Z ++ (Y ++ Letter.inv x :: X))) := by
  suffices h : ∀ a, Fresh a X → Fresh a Y → Fresh a Z →
      WordEquiv ((a, true) :: (Y ++ (Z ++ (a, false) :: X)))
        ((a, true) :: (Z ++ (Y ++ (a, false) :: X))) by
    obtain ⟨a, s⟩ := x
    have h1 := h a hX hY hZ
    cases s
    · have h2 := (map_swapLetter _ a a true).symm.trans (h1.trans (map_swapLetter _ a a true))
      simpa [flipLetter hX, flipLetter hY, flipLetter hZ, Letter.inv] using h2
    · exact h1
  intro a hX hY hZ
  obtain ⟨c, hc⟩ := exists_fresh ((a, true) :: (X ++ (Y ++ Z)))
  simp only [fresh_cons, fresh_append] at hc
  obtain ⟨hca, hcX, hcY, hcZ⟩ := hc
  have h0 : WordEquiv ((a, true) :: (Y ++ (Z ++ (a, false) :: X)))
      ((X ++ [(a, true)]) ++ Y ++ ((Z ++ [(a, false)]) ++ [])) :=
    of_rotate ((a, true) :: (Y ++ (Z ++ [(a, false)]))) X (by simp) (by simp)
  have h1 : WordEquiv ((X ++ [(a, true)]) ++ Y ++ ((Z ++ [(a, false)]) ++ []))
      ((Y ++ (c, true) :: X) ++ ((c, false) :: Z)) :=
    of_merge (a := a) (c := c) (X ++ [(a, true)]) Y (Z ++ [(a, false)]) []
      (Y ++ (c, true) :: X) ((c, false) :: Z) (by simp) (by simp) (by simp [hca, hcX, hcY])
      (by simp [hca, hcZ])
      (by simp) (by simp) (by simp [hX, hY, hca.symm]) (by simp [hZ, hca.symm]) false (by simp)
      (by simp)
  have h3 := map_swapLetter ((Y ++ (c, true) :: X) ++ ((c, false) :: Z)) a c true
  simp only [List.map_cons, List.map_append, map_swapLetter_eq hX hcX, map_swapLetter_eq hY hcY,
    map_swapLetter_eq hZ hcZ] at h3
  have h4 : ∀ s, swapLetter a c true (c, s) = (a, !s) := by simp [swapLetter]
  rw [h4, h4] at h3
  refine h0.trans (h1.trans (h3.trans ?_))
  exact of_rotate (Y ++ (a, false) :: X) ((a, true) :: Z) (by simp) (by simp)

/-- **Handles**: `x P y Q x⁻¹ R y⁻¹ S ~ x y x⁻¹ y⁻¹ S R Q P`. -/
theorem handle (hxy : x.1 ≠ y.1) (hxP : Fresh x.1 P) (hxQ : Fresh x.1 Q) (hxR : Fresh x.1 R)
    (hxS : Fresh x.1 S) (hyP : Fresh y.1 P) (hyQ : Fresh y.1 Q) (hyR : Fresh y.1 R)
    (hyS : Fresh y.1 S) :
    WordEquiv (x :: (P ++ y :: (Q ++ Letter.inv x :: (R ++ Letter.inv y :: S))))
      (x :: y :: Letter.inv x :: Letter.inv y :: (S ++ (R ++ (Q ++ P)))) := by
  have h1 := conjugate (x := x) (Y := P) (Z := y :: Q) (X := R ++ Letter.inv y :: S)
    (by simp [*, hxy.symm]) hxP (by simp [*, hxy.symm])
  have h2 : WordEquiv (x :: ((y :: Q) ++ (P ++ Letter.inv x :: (R ++ Letter.inv y :: S))))
      (y :: ((Q ++ P) ++ ((Letter.inv x :: R) ++ Letter.inv y :: (S ++ [x])))) :=
    of_rotate [x] (y :: (Q ++ (P ++ Letter.inv x :: (R ++ Letter.inv y :: S)))) (by simp) (by simp)
  have h3 := conjugate (x := y) (Y := Q ++ P) (Z := Letter.inv x :: R) (X := S ++ [x])
    (by simp [*]) (by simp [*]) (by simp [*])
  have h4 : WordEquiv (y :: ((Letter.inv x :: R) ++ ((Q ++ P) ++ Letter.inv y :: (S ++ [x]))))
      (Letter.inv x :: ((R ++ (Q ++ P)) ++ ((Letter.inv y :: S) ++
        Letter.inv (Letter.inv x) :: [y]))) :=
    of_rotate [y] (Letter.inv x :: (R ++ ((Q ++ P) ++ Letter.inv y :: (S ++ [x]))))
      (by simp) (by simp)
  have h5 := conjugate (x := Letter.inv x) (Y := R ++ (Q ++ P)) (Z := Letter.inv y :: S) (X := [y])
    (by simp [hxy.symm]) (by simp [*]) (by simp [*, hxy.symm])
  have h6 : WordEquiv (Letter.inv x :: ((Letter.inv y :: S) ++ ((R ++ (Q ++ P)) ++
      Letter.inv (Letter.inv x) :: [y])))
      (x :: y :: Letter.inv x :: Letter.inv y :: (S ++ (R ++ (Q ++ P)))) :=
    of_rotate (Letter.inv x :: Letter.inv y :: (S ++ (R ++ (Q ++ P)))) [x, y] (by simp) (by simp)
  have h0 : x :: (P ++ y :: (Q ++ Letter.inv x :: (R ++ Letter.inv y :: S))) =
      x :: (P ++ ((y :: Q) ++ Letter.inv x :: (R ++ Letter.inv y :: S))) := by simp
  rw [h0]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- After a handle the word can be permuted cyclically. -/
theorem handle_comm (hxy : x.1 ≠ y.1) (hxX : Fresh x.1 X) (hxY : Fresh x.1 Y) (hyX : Fresh y.1 X)
    (hyY : Fresh y.1 Y) :
    WordEquiv (x :: y :: Letter.inv x :: Letter.inv y :: (X ++ Y))
      (x :: y :: Letter.inv x :: Letter.inv y :: (Y ++ X)) := by
  have h1 : WordEquiv (x :: y :: Letter.inv x :: Letter.inv y :: (X ++ Y))
      (Letter.inv y :: (X ++ ((Y ++ [x]) ++ Letter.inv (Letter.inv y) :: [Letter.inv x]))) :=
    of_rotate [x, y, Letter.inv x] (Letter.inv y :: (X ++ Y)) (by simp) (by simp)
  have h2 := conjugate (x := Letter.inv y) (Y := X) (Z := Y ++ [x]) (X := [Letter.inv x])
    (by simp [hxy]) (by simp [*]) (by simp [*])
  have h3 : WordEquiv (Letter.inv y :: ((Y ++ [x]) ++ (X ++ Letter.inv (Letter.inv y) ::
      [Letter.inv x])))
      (x :: (X ++ y :: ([] ++ Letter.inv x :: ([] ++ Letter.inv y :: Y)))) :=
    of_rotate (Letter.inv y :: Y) (x :: (X ++ [y, Letter.inv x])) (by simp) (by simp)
  have h4 := handle (P := X) (Q := []) (R := []) (S := Y) hxy hxX (by simp) (by simp) hxY hyX
    (by simp) (by simp) hyY
  simpa using h1.trans (h2.trans (h3.trans h4))

/-- Two consecutive sides `x x⁻¹` can be removed. -/
theorem cancel (hu : u ≠ []) (hx : Fresh x.1 u) :
    WordEquiv (u ++ [x, Letter.inv x]) u :=
  nonempty_homeomorph_cancel hu hx x.2

/-- After a crosscap the word can be permuted cyclically. -/
theorem square_comm (hX : Fresh x.1 X) (hY : Fresh x.1 Y) :
    WordEquiv (x :: x :: (X ++ Y)) (x :: x :: (Y ++ X)) := by
  suffices key : ∀ {a d : Letter}, a.1 ≠ d.1 → ∀ W, Fresh a.1 W → Fresh d.1 W →
      WordEquiv (d :: (W ++ Letter.inv d :: [a, a])) (Letter.inv d :: Letter.inv d :: invWord W) by
    obtain ⟨c, hc⟩ := exists_fresh (x :: (X ++ Y))
    simp only [fresh_cons, fresh_append] at hc
    obtain ⟨hcx, hcX, hcY⟩ := hc
    let a : Letter := (c, true)
    have h1 := key (a := a) (d := Letter.inv x) hcx.symm (invWord Y ++ invWord X)
      (by simp [hcX, hcY, a]) (by simp [hX, hY])
    have h2 := key (a := a) (d := Letter.inv x) hcx.symm (invWord X ++ invWord Y)
      (by simp [hcX, hcY, a]) (by simp [hX, hY])
    have h3 := conjugate (x := Letter.inv x) (Y := invWord Y) (Z := invWord X) (X := [a, a])
      (by simp [a, hcx.symm]) (by simp [hY]) (by simp [hX])
    simp only [invWord_append, invWord_invWord, Letter.inv_inv, List.append_assoc] at h1 h2 h3
    exact h1.symm.trans (h3.trans h2)
  intro a d had W haW hdW
  have h1 : WordEquiv (d :: (W ++ Letter.inv d :: [a, a]))
      (a :: a :: (invWord [Letter.inv d] ++ (W ++ [Letter.inv d]))) :=
    of_rotate (d :: (W ++ [Letter.inv d])) [a, a] (by simp) (by simp)
  have h2 := (square (x := a) (Q := W ++ [Letter.inv d]) (P := [Letter.inv d])
    (by simp [haW, had.symm]) (by simp [had.symm])).symm
  have h3 : WordEquiv (a :: ((W ++ [Letter.inv d]) ++ a :: [Letter.inv d]))
      (Letter.inv d :: ([a] ++ Letter.inv d :: (a :: W))) :=
    of_rotate (a :: W) [Letter.inv d, a, Letter.inv d] (by simp) (by simp)
  have h4 := square (x := Letter.inv d) (Q := [a]) (P := a :: W) (by simp [had])
    (by simp [had, hdW])
  have h5 := cancel (x := Letter.inv a) (u := Letter.inv d :: Letter.inv d :: invWord W)
    (by simp) (by simp [had.symm, haW])
  simp only [invWord_cons, Letter.inv_inv, List.append_assoc, List.cons_append, List.nil_append]
    at h1 h2 h3 h4 h5 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Dyck's relation**: a crosscap and a handle are three crosscaps. -/
theorem dyck (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) (hx : Fresh x.1 W)
    (hy : Fresh y.1 W) (hz : Fresh z.1 W) :
    WordEquiv (z :: z :: x :: y :: Letter.inv x :: Letter.inv y :: W)
      (Letter.inv z :: Letter.inv z :: Letter.inv y :: Letter.inv y :: Letter.inv x ::
        Letter.inv x :: invWord W) := by
  have h1 := (square (x := z) (Q := Letter.inv x :: Letter.inv y :: W)
    (P := [Letter.inv y, Letter.inv x]) (by simp [*]) (by simp [*])).symm
  have h2 : WordEquiv (z :: ((Letter.inv x :: Letter.inv y :: W) ++ z :: [Letter.inv y,
      Letter.inv x])) (Letter.inv y :: ((W ++ [z]) ++ Letter.inv y ::
        [Letter.inv x, z, Letter.inv x])) :=
    of_rotate [z, Letter.inv x] (Letter.inv y :: (W ++ z :: [Letter.inv y, Letter.inv x]))
      (by simp) (by simp)
  have h3 := square (x := Letter.inv y) (Q := W ++ [z]) (P := [Letter.inv x, z, Letter.inv x])
    (by simp [*, hyz.symm]) (by simp [hxy, hyz.symm])
  have h4 : WordEquiv (Letter.inv y :: Letter.inv y :: (invWord [Letter.inv x, z, Letter.inv x] ++
      (W ++ [z]))) (x :: ([Letter.inv z] ++ x :: (W ++ [z, Letter.inv y, Letter.inv y]))) :=
    of_rotate [Letter.inv y, Letter.inv y] (x :: Letter.inv z :: x :: (W ++ [z]))
      (by simp) (by simp)
  have h5 := square (x := x) (Q := [Letter.inv z]) (P := W ++ [z, Letter.inv y, Letter.inv y])
    (by simp [hxz.symm]) (by simp [*, hxy.symm, hxz.symm])
  have h6 : WordEquiv (x :: x :: (invWord (W ++ [z, Letter.inv y, Letter.inv y]) ++
      [Letter.inv z])) (Letter.inv z :: (invWord W ++ Letter.inv z :: [x, x, y, y])) :=
    of_rotate [x, x, y, y] (Letter.inv z :: (invWord W ++ [Letter.inv z])) (by simp) (by simp)
  have h7 := square (x := Letter.inv z) (Q := invWord W) (P := [x, x, y, y]) (by simp [*])
    (by simp [hxz, hyz])
  simpa using h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

end WordEquiv

end TopComb.TriangulatedSurfaces
