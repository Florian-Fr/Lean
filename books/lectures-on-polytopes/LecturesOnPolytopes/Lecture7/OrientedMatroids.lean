module

public import TopComb.OrientedMatroid.FacePoset
public import TopComb.PseudosphereArrangements.Classification
public import TopComb.PseudosphereArrangements.SphereRepresentation

/-!
# Lecture 7: oriented matroids and pseudosphere arrangements

G. M. Ziegler, *Lectures on Polytopes*, Section 7.4, pp. 209 and 215–216.

An arrangement of linear pseudohyperplanes in `ℝ^(n+1)` is given here by its intersection with the
unit sphere: `TopComb.PseudosphereArrangement I (UnitSphere n)` is the type of the arrangements of
distinct pseudospheres in the sphere of dimension `n`, each with a choice of a positive side. The
sign vector of a point records its position with respect to all pseudospheres.
-/

public section

open Set TopComb TopComb.SignVector TopComb.OrientedMatroid TopComb.PseudosphereArrangements

namespace LecturesOnPolytopes

/-- **Definition 7.21** (p. 209). A set of sign vectors is the set of the covectors of an oriented
matroid if and only if it satisfies the axioms (V0)–(V3): it contains `0`, it is closed under
negation and composition, and for two of its elements `X`, `Y` and an element `e` of their
separation set it contains a vector that is zero at `e` and agrees with the composition of `X` and
`Y` outside the separation set. -/
theorem definition_7_21 {ι : Type*} (𝒱 : Set (ι → SignType)) :
    (∃ M : OrientedMatroid ι, M.covectors = 𝒱) ↔
      0 ∈ 𝒱 ∧ (∀ X ∈ 𝒱, -X ∈ 𝒱) ∧
      (∀ X ∈ 𝒱, ∀ Y ∈ 𝒱, (fun i => if X i = 0 then Y i else X i) ∈ 𝒱) ∧
      ∀ X ∈ 𝒱, ∀ Y ∈ 𝒱, ∀ e, X e ≠ 0 ∧ X e = -Y e → ∃ Z ∈ 𝒱, Z e = 0 ∧
        ∀ i, ¬(X i ≠ 0 ∧ X i = -Y i) → Z i = if X i = 0 then Y i else X i :=
  ⟨fun ⟨M, hM⟩ => hM ▸ ⟨M.zero_mem, fun _ => M.neg_mem, fun _ hX _ hY => M.comp_mem hX hY,
    fun _ hX _ hY _ he => M.elim hX hY he⟩, fun ⟨h0, h1, h2, h3⟩ =>
    ⟨⟨𝒱, h0, fun hX => h1 _ hX, fun hX hY => h2 _ hX _ hY, fun hX hY _ he => h3 _ hX _ hY _ he⟩,
      rfl⟩⟩

/-- **The rank** (Definition 7.21, p. 209). The rank of an oriented matroid on a finite set is the
largest length `r` of a chain `0 < X₁ < ⋯ < X_r` of covectors in the conformal order. -/
theorem definition_7_21_rank {ι : Type*} [Finite ι] (M : OrientedMatroid ι) :
    IsGreatest {r | ∃ X : Fin (r + 1) → M.Covector, StrictMono X ∧ (X 0).1 = 0} M.rank := by
  constructor
  · have key : ∀ (k : ℕ) (Y : M.Covector), M.corank Y.1 = k →
        ∃ X : Fin (k + 1) → M.Covector, StrictMono X ∧ (X 0).1 = 0 ∧ X (Fin.last k) = Y := by
      intro k
      induction k with
      | zero =>
        intro Y hY
        exact ⟨fun _ => Y, fun i j h => absurd h (by omega), (M.corank_eq_zero_iff Y.2).1 hY, rfl⟩
      | succ k ih =>
        intro Y hY
        have hlt : (⟨0, M.zero_mem⟩ : M.Covector) < Y := by
          refine Covector.lt_iff.2 ⟨zero_conforms _, fun h => ?_⟩
          rw [← h, corank_zero] at hY
          omega
        obtain ⟨Z, -, hZY⟩ := exists_le_covBy_of_lt hlt
        obtain ⟨X, hX, hX0, hXl⟩ := ih Z (by have := corank_eq_of_covBy hZY; omega)
        refine ⟨Fin.snoc X Y, ?_, ?_, Fin.snoc_last _ _⟩
        · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
          rw [Fin.snoc_castSucc]
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hX j.castSucc_lt_succ
          · rw [Fin.succ_last, Fin.snoc_last, hXl]
            exact hZY.lt
        · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
          exact hX0
    have : Nonempty M.Covector := ⟨⟨0, M.zero_mem⟩⟩
    obtain ⟨T, hT⟩ := Finite.exists_max fun X : M.Covector => M.corank X.1
    have hmax : IsMax T := fun Y hY => by
      by_contra h
      have hlt := Covector.lt_iff.1 (lt_of_le_not_ge hY h)
      exact (corank_lt Y.2 hlt.1 hlt.2).not_ge (hT Y)
    have hrank : M.corank T.1 = M.rank := (mem_topes_iff_corank T.2).1 (mem_topes_iff_isMax.2 hmax)
    obtain ⟨X, hX, hX0, -⟩ := key _ T hrank
    exact ⟨X, hX, hX0⟩
  · rintro r ⟨X, hX, -⟩
    have key : ∀ i : Fin (r + 1), (i : ℕ) ≤ M.corank (X i).1 := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h := Covector.lt_iff.1 (hX i.castSucc_lt_succ)
        have := corank_lt (X i.succ).2 h.1 h.2
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
    exact (key (Fin.last r)).trans (corank_le_rank _ _)

/-- **The topological representation theorem, first part** (p. 215). Every finite arrangement of
pseudospheres in the sphere of dimension `n` gives an oriented matroid, whose covectors are `0` and
the sign vectors of the points of the sphere. The rank is `n + 1` if the pseudospheres have no
common point. -/
theorem page_215_arrangement {I : Type*} [Finite I] {n : ℕ}
    (𝒜 : PseudosphereArrangement I (UnitSphere n)) :
    (∀ X, X ∈ 𝒜.toOrientedMatroid.covectors ↔ X = 0 ∨ ∃ x, 𝒜.sign x = X) ∧
      (⋂ i, 𝒜.pseudosphere i = ∅ → 𝒜.toOrientedMatroid.rank = n + 1) :=
  ⟨fun _ => 𝒜.mem_covectors, 𝒜.rank_toOrientedMatroid⟩

/-- **The topological representation theorem, second part** (p. 215). Every oriented matroid of rank
`n + 1` on a finite set, without loops and without parallel elements, is the oriented matroid of an
arrangement of pseudospheres in the sphere of dimension `n` that have no common point. -/
theorem page_215_representation {I : Type*} [Finite I] (M : OrientedMatroid I) {n : ℕ}
    (hr : M.rank = n + 1) (hloop : ∀ i, ∃ X ∈ M.covectors, X i ≠ 0)
    (hpar : ∀ i j, i ≠ j → ∃ X ∈ M.covectors, X i = 0 ∧ X j ≠ 0) :
    ∃ 𝒜 : PseudosphereArrangement I (UnitSphere n),
      ⋂ i, 𝒜.pseudosphere i = ∅ ∧ 𝒜.toOrientedMatroid = M :=
  exists_pseudosphereArrangement M hr hloop fun i j h => hpar i j h

/-- **The topological representation theorem, uniqueness** (pp. 215–216). Two finite arrangements of
pseudospheres in the sphere of dimension `n` are carried to each other by a homeomorphism of the
sphere if and only if their oriented matroids agree up to a relabeling `π` and changes `ε` of the
positive sides. -/
theorem page_216_uniqueness {I J : Type*} [Finite I] [Finite J] {n : ℕ}
    (𝒜 : PseudosphereArrangement I (UnitSphere n)) (ℬ : PseudosphereArrangement J (UnitSphere n)) :
    (∃ φ : UnitSphere n ≃ₜ UnitSphere n,
        (fun S => φ '' S) '' range 𝒜.pseudosphere = range ℬ.pseudosphere) ↔
      ∃ (π : I ≃ J) (ε : I → ℤˣ), IsSignedIso 𝒜.toOrientedMatroid ℬ.toOrientedMatroid π ε :=
  (𝒜.equivalent_iff_nonempty_iso ℬ).trans
    InvolutionOrientedMatroid.nonempty_iso_ofOrientedMatroid_iff

end LecturesOnPolytopes
