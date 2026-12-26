module

public import TopComb.CubeComplexes.SquareComplex
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The group of homotopy classes of words in a square complex

The words in the oriented edges of a square complex `S`, up to flips of squares and cancellation of
edges with their reverses, form a group `SquareComplex.WordGroup S`. The words need not be edge
paths. The product `ofWord S u * ofWord S v` is the class of the word `u` followed by `v`; since the
head of a list is its last edge, this is the list `v ++ u`. If `S` has only one vertex, this is the
fundamental group of `S`.
-/

@[expose] public section

namespace TopComb.CubeComplexes.SquareComplex

variable {V E : Type*} {S : SquareComplex V E}

/-- The word with the edges in opposite order and direction. -/
def reverseWord (S : SquareComplex V E) (w : List E) : List E := (w.map S.rev).reverse

@[simp] theorem reverseWord_nil : S.reverseWord [] = [] := rfl

@[simp] theorem reverseWord_cons (e : E) (w : List E) :
    S.reverseWord (e :: w) = S.reverseWord w ++ [S.rev e] := by simp [reverseWord]

theorem append_reverseWord (w : List E) : S.PathHomotopic (w ++ S.reverseWord w) [] := by
  induction w with
  | nil => exact .refl _
  | cons e w ih =>
    rw [reverseWord_cons, List.cons_append, ← List.append_assoc]
    refine ((ih.append_right [S.rev e]).cons e).trans ?_
    have := PathHomotopic.backtrack (S := S) (S.rev e) []
    rwa [S.rev_rev] at this

theorem PathHomotopic.reverseWord {w w' : List E} (h : S.PathHomotopic w w') :
    S.PathHomotopic (S.reverseWord w) (S.reverseWord w') := by
  induction h with
  | rel w w' h =>
    induction h with
    | flip h w =>
      simp only [reverseWord_cons, List.append_assoc]
      exact PathHomotopic.append_left _ (.rel _ _ (.flip (flip_reverse h) []))
    | backtrack e w =>
      simp only [reverseWord_cons, List.append_assoc, S.rev_rev]
      have := (PathHomotopic.backtrack (S := S) e []).append_left (S.reverseWord w)
      rwa [List.append_nil] at this
    | cons e _ ih =>
      rw [reverseWord_cons, reverseWord_cons]
      exact ih.append_right _
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (S) in
/-- Homotopy of words as an equivalence relation. -/
def wordSetoid : Setoid (List E) where
  r := S.PathHomotopic
  iseqv := ⟨PathHomotopic.refl, PathHomotopic.symm, PathHomotopic.trans⟩

variable (S) in
/-- The homotopy classes of words in the oriented edges of a square complex. -/
def WordGroup : Type _ := Quotient S.wordSetoid

namespace WordGroup

/-- The class of a word. -/
def ofWord (S : SquareComplex V E) (w : List E) : S.WordGroup := Quotient.mk S.wordSetoid w

theorem ofWord_eq_ofWord {w w' : List E} : ofWord S w = ofWord S w' ↔ S.PathHomotopic w w' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem ofWord_surjective (a : S.WordGroup) : ∃ w, ofWord S w = a := Quotient.exists_rep a

instance : Mul S.WordGroup :=
  ⟨Quotient.map₂ (fun u v => v ++ u) fun _ _ h _ _ h' => PathHomotopic.append h' h⟩

instance : One S.WordGroup := ⟨ofWord S []⟩

instance : Inv S.WordGroup := ⟨Quotient.map S.reverseWord fun _ _ h => PathHomotopic.reverseWord h⟩

theorem ofWord_mul (u v : List E) : ofWord S u * ofWord S v = ofWord S (v ++ u) := rfl

theorem ofWord_nil : ofWord S [] = 1 := rfl

theorem inv_ofWord (w : List E) : (ofWord S w)⁻¹ = ofWord S (S.reverseWord w) := rfl

/-- **The group of words** in the oriented edges of a square complex. -/
instance : Group S.WordGroup :=
  Group.ofLeftAxioms
    (by
      intro a b c
      obtain ⟨u, rfl⟩ := ofWord_surjective a
      obtain ⟨v, rfl⟩ := ofWord_surjective b
      obtain ⟨w, rfl⟩ := ofWord_surjective c
      simp only [ofWord_mul, List.append_assoc])
    (by
      intro a
      obtain ⟨u, rfl⟩ := ofWord_surjective a
      rw [← ofWord_nil, ofWord_mul, List.append_nil])
    (by
      intro a
      obtain ⟨u, rfl⟩ := ofWord_surjective a
      rw [inv_ofWord, ofWord_mul, ← ofWord_nil, ofWord_eq_ofWord]
      exact append_reverseWord u)

theorem ofWord_cons (e : E) (w : List E) : ofWord S (e :: w) = ofWord S w * ofWord S [e] := rfl

/-- The reverse of an edge is its inverse. -/
theorem ofWord_rev (e : E) : ofWord S [S.rev e] = (ofWord S [e])⁻¹ := rfl

/-- The relation of a square. -/
theorem ofWord_mul_of_flip {e f e' f' : E} (h : S.flip e f e' f') :
    ofWord S [e] * ofWord S [f] = ofWord S [e'] * ofWord S [f'] :=
  ofWord_eq_ofWord.2 (FlipEquiv.of_flip h []).pathHomotopic

/-- **The universal property of the group of words.** A map from the oriented edges to a group that
maps reverses to inverses and respects squares extends to the group of words. -/
def lift {H : Type*} [Group H] (φ : E → H) (hrev : ∀ e, φ (S.rev e) = (φ e)⁻¹)
    (hflip : ∀ e f e' f', S.flip e f e' f' → φ e * φ f = φ e' * φ f') : S.WordGroup →* H where
  toFun := Quotient.lift (fun w => (w.map φ).reverse.prod) fun w w' h => by
    change S.PathHomotopic w w' at h
    induction h with
    | rel w w' h =>
      induction h with
      | flip h w => simp [hflip _ _ _ _ h]
      | backtrack e w => simp [hrev]
      | cons e _ ih => simp only [List.map_cons, List.reverse_cons, List.prod_append, ih]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨u, rfl⟩ := ofWord_surjective a
    obtain ⟨v, rfl⟩ := ofWord_surjective b
    change ((v ++ u).map φ).reverse.prod = (u.map φ).reverse.prod * (v.map φ).reverse.prod
    simp

theorem lift_ofWord {H : Type*} [Group H] (φ : E → H) (hrev : ∀ e, φ (S.rev e) = (φ e)⁻¹)
    (hflip : ∀ e f e' f', S.flip e f e' f' → φ e * φ f = φ e' * φ f') (w : List E) :
    lift φ hrev hflip (ofWord S w) = (w.map φ).reverse.prod := rfl

/-- A homomorphism from the group of words is determined by its values on the edges. -/
theorem hom_ext {H : Type*} [Group H] {φ ψ : S.WordGroup →* H}
    (h : ∀ e, φ (ofWord S [e]) = ψ (ofWord S [e])) : φ = ψ := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨w, rfl⟩ := ofWord_surjective a
  induction w with
  | nil => rw [ofWord_nil, map_one, map_one]
  | cons e w ih => rw [ofWord_cons, map_mul, map_mul, ih, h]

/-- **The word problem.** In a nonpositively curved square complex, two reduced words represent the
same element if and only if they differ by a sequence of flips of squares. -/
theorem ofWord_eq_iff_of_isReduced (hS : S.IsNonpositivelyCurved) {w w' : List E}
    (hw : S.IsReduced w) (hw' : S.IsReduced w') :
    ofWord S w = ofWord S w' ↔ S.FlipEquiv w w' :=
  ofWord_eq_ofWord.trans
    ⟨fun h => hw.flipEquiv_of_pathHomotopic hS hw' h, fun h => h.pathHomotopic⟩

/-- A reduced word represents the neutral element only if it is empty. -/
theorem ofWord_eq_one_iff_of_isReduced (hS : S.IsNonpositivelyCurved) {w : List E}
    (hw : S.IsReduced w) : ofWord S w = 1 ↔ w = [] := by
  rw [← ofWord_nil, ofWord_eq_iff_of_isReduced hS hw isReduced_nil]
  exact ⟨fun h => h.eq_nil, fun h => h ▸ .refl _⟩

end WordGroup

end TopComb.CubeComplexes.SquareComplex
