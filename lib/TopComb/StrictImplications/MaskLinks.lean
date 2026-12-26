module

public import TopComb.StrictImplications.MaskCertificates

/-!
# Links and connectedness of complexes given by bit masks

The complexes are given by lists of natural numbers as in
`TauCeti.PreAbstractSimplicialComplex.ofMasks`.

* `TopComb.StrictImplications.link_ofMasks`, `TopComb.StrictImplications.deletion_ofMasks`: the
  lists for the link and for the deletion of a vertex.
* `TopComb.StrictImplications.checkConnected`: a Boolean test that shows that any two vertices of
  the complex are joined by a path of edges (`reflTransGen_ofMasks`).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.StrictImplications

variable {n : ℕ} {G : List ℕ}

/-- The masks of the facets of the link of the vertex `v`. -/
def linkMasks (G : List ℕ) (v : ℕ) : List ℕ := (G.filter (·.testBit v)).map (· ^^^ 2 ^ v)

/-- The masks of faces that generate the deletion of the vertex `v`. -/
def deletionMasks (G : List ℕ) (v : ℕ) : List ℕ :=
  G.map fun g => if g.testBit v then g ^^^ 2 ^ v else g

theorem link_ofMasks (v : Fin n) : link (ofMasks n G) {v} = ofMasks n (linkMasks G v) := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_link_nonempty, mem_ofMasks, linkMasks, List.mem_map, List.mem_filter,
    disjoint_singleton_right]
  constructor
  · rintro ⟨hne, hv, -, g, hg, hσ⟩
    have hgv : g.testBit v = true := mem_maskFace.1 (hσ (by simp))
    refine ⟨hne, _, ⟨g, ⟨hg, hgv⟩, rfl⟩, ?_⟩
    rw [maskFace_xor_two_pow v hgv]
    exact subset_erase.2 ⟨subset_union_left.trans hσ, hv⟩
  · rintro ⟨hne, -, ⟨g, ⟨hg, hgv⟩, rfl⟩, hσ⟩
    rw [maskFace_xor_two_pow v hgv, subset_erase] at hσ
    exact ⟨hne, hσ.2, hne.mono subset_union_left, g, hg,
      union_subset hσ.1 (singleton_subset_iff.2 (mem_maskFace.2 hgv))⟩

theorem deletion_ofMasks (v : Fin n) :
    deletion (ofMasks n G) {v} = ofMasks n (deletionMasks G v) := by
  have key : ∀ (g : ℕ) (σ : Finset (Fin n)), σ ⊆ maskFace n (if g.testBit v then g ^^^ 2 ^ (v : ℕ)
      else g) ↔ σ ⊆ maskFace n g ∧ v ∉ σ := by
    intro g σ
    split_ifs with hgv
    · rw [maskFace_xor_two_pow v hgv, subset_erase]
    · exact ⟨fun h => ⟨h, fun hv => hgv (mem_maskFace.1 (h hv))⟩, fun h => h.1⟩
  refine SetLike.ext fun σ => ?_
  simp only [mem_deletion, mem_ofMasks, deletionMasks, List.mem_map, singleton_subset_iff,
    exists_exists_and_eq_and, key]
  exact ⟨fun ⟨⟨hne, g, hg, h⟩, hv⟩ => ⟨hne, g, hg, h, hv⟩,
    fun ⟨hne, g, hg, h, hv⟩ => ⟨⟨hne, g, hg, h⟩, hv⟩⟩

/-! ### Connectedness -/

/-- The union of the set of vertices `r` with all faces in the list that meet the set, one after the
other. -/
def growMask (G : List ℕ) (r : ℕ) : ℕ :=
  G.foldl (fun r g => if g &&& r == 0 then r else r ||| g) r

/-- The test that all faces in the list can be reached from one vertex by faces that intersect. -/
def checkConnected (n : ℕ) (G : List ℕ) : Bool :=
  G.all (fun g => decide (g < 2 ^ n)) && (List.range n).any fun i =>
    let r := Nat.repeat (growMask G) n (2 ^ i)
    G.all fun g => g &&& r == g

/-- Two vertices of an accepted complex are joined by a path of edges. -/
theorem reflTransGen_ofMasks (h : checkConnected n G = true) (a b : Fin n)
    (ha : {a} ∈ ofMasks n G) (hb : {b} ∈ ofMasks n G) :
    Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin n)) ∈ ofMasks n G) a b := by
  simp only [checkConnected, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hG, i, hi, hr⟩ := h
  let E : Fin n → Fin n → Prop := fun x y => ({x, y} : Finset (Fin n)) ∈ ofMasks n G
  let P : ℕ → Prop := fun r => ∀ x : Fin n, r.testBit x = true → Relation.ReflTransGen E ⟨i, hi⟩ x
  have hstep : ∀ F : List ℕ, (∀ g ∈ F, g ∈ G) → ∀ r, P r →
      P (F.foldl (fun r g => if g &&& r == 0 then r else r ||| g) r) := by
    intro F
    induction F with
    | nil => exact fun _ _ h => h
    | cons g F ih =>
      intro hF r hP
      refine ih (fun g hg => hF g (List.mem_cons_of_mem _ hg)) _ ?_
      have hg := hF g List.mem_cons_self
      change P (if (g &&& r == 0) = true then r else r ||| g)
      split_ifs with h₀
      · exact hP
      · rw [beq_iff_eq] at h₀
        obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h₀
        rw [Nat.testBit_and, Bool.and_eq_true] at hj
        have hjn : j < n := by
          by_contra hjn
          rw [Nat.testBit_lt_two_pow ((hG g hg).trans_le
            (Nat.pow_le_pow_right Nat.two_pos (not_lt.1 hjn)))] at hj
          exact Bool.false_ne_true hj.1
        intro x hx
        rw [Nat.testBit_or, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact hP x hx
        · refine (hP ⟨j, hjn⟩ hj.2).tail (mem_ofMasks.2 ⟨insert_nonempty _ _, g, hg, ?_⟩)
          exact insert_subset (mem_maskFace.2 hj.1) (singleton_subset_iff.2 (mem_maskFace.2 hx))
  have hrep : ∀ k, P (Nat.repeat (growMask G) k (2 ^ i)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have : i = x := by simpa [Nat.repeat, Nat.testBit_two_pow] using hx
      have : (⟨i, hi⟩ : Fin n) = x := Fin.ext this
      exact this ▸ .refl
    | succ k ih => exact hstep G (fun _ h => h) _ ih
  have hreach : ∀ x : Fin n, {x} ∈ ofMasks n G → Relation.ReflTransGen E ⟨i, hi⟩ x := by
    intro x hx
    obtain ⟨-, g, hg, hxg⟩ := mem_ofMasks.1 hx
    have hxg := mem_maskFace.1 (singleton_subset_iff.1 hxg)
    refine hrep n x ?_
    rw [← hr g hg, Nat.testBit_and, Bool.and_eq_true] at hxg
    exact hxg.2
  have hsymm : ∀ x, Relation.ReflTransGen E ⟨i, hi⟩ x → Relation.ReflTransGen E x ⟨i, hi⟩ := by
    intro x hx
    induction hx with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      refine .head ?_ ih
      change ({y, x} : Finset (Fin n)) ∈ ofMasks n G
      rw [pair_comm]
      exact hxy
  exact (hsymm a (hreach a ha)).trans (hreach b hb)

end TopComb.StrictImplications
