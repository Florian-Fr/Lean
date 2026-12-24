module

public import TopComb.AcyclicCat.Nerve
public import TopComb.Morse.Main
public import TopComb.SpectralSequence.Cells

@[expose] public section

/-!
# Cochains and acyclic matchings with one critical vertex

Let `X` be a nonsingular simplicial set, for instance the simplicial set of a simplicial complex
with ordered vertices, and let `S` be a finite set of nondegenerate simplices that is closed under
passing to faces. Suppose that there is an acyclic matching on the nondegenerate simplices of `X`
such that `S` is a union of matched pairs and one critical vertex `c`. Then the cellular cochains on
`S` with values in any module have the cohomology of a point:

* `TopComb.eq_const_of_isAcyclic`: a cocycle of degree `0` on `S` is constant;
* `TopComb.exists_cellCobd_eq_of_isAcyclic`: a cocycle of positive degree on `S` is a coboundary on
  `S`.

This is an elementary form of a statement of discrete Morse theory, with explicit cochains. It is
used in `TopComb.Shelling.Cohomology` to find a basis of the cohomology of a shellable complex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.3(3), pp. 212–213.
-/

universe u w

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace TopComb

variable {R : Type*} [Ring R] {M : Type w} [AddCommGroup M] [Module R M] {X : SSet.{u}}

/-- Nondegenerate simplices of the same dimension are equal as elements of `X.N` if and only if they
are equal. -/
theorem nMk_eq_nMk_iff {n : ℕ} {σ τ : X _⦋n⦌} {hσ : σ ∈ X.nonDegenerate n}
    {hτ : τ ∈ X.nonDegenerate n} : N.mk σ hσ = N.mk τ hτ ↔ σ = τ := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have h' : (⟨n, σ⟩ : Σ n : ℕ, X _⦋n⦌) = ⟨n, τ⟩ :=
    congrArg (fun x : X.N => (⟨x.dim, x.simplex⟩ : Σ n : ℕ, X _⦋n⦌)) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

/-- If a cochain vanishes on all faces of codimension one of `σ` with one exception, the value of
its coboundary at `σ` is the value at this face, up to the sign. -/
theorem cellCobd_eq_single {n : ℕ} (φ : X _⦋n⦌ → M) {σ : X _⦋n + 1⦌} (i : Fin (n + 2))
    (h : ∀ j ≠ i, φ (X.δ j σ) = 0) :
    cellCobd R M X n φ σ = (-1 : ℤ) ^ (i : ℕ) • φ (X.δ i σ) := by
  rw [cellCobd_apply]
  exact Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, smul_zero])
    fun hi => (hi (Finset.mem_univ i)).elim

theorem negOnePow_smul_negOnePow_smul (i : ℕ) (m : M) :
    (-1 : ℤ) ^ i • (-1 : ℤ) ^ i • m = m := by
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_smul]

/-- The coboundary of a constant function on the vertices is zero. -/
theorem cellCobd_const (m : M) (σ : X _⦋1⦌) : cellCobd R M X 0 (fun _ => m) σ = 0 := by
  rw [cellCobd_apply, Fin.sum_univ_two]
  simp

variable [X.Nonsingular] {A : PosetMatching X.N}

/-- The cohomology of a set of simplices with an acyclic matching with one critical vertex. -/
private theorem cohomology_aux (hA : A.IsAcyclic) {c : X _⦋0⦌} {hc : c ∈ X.nonDegenerate 0}
    (hcrit : N.mk c hc ∈ A.critical) (k : ℕ) : ∀ S : Set X.N, S.Finite → S.ncard = k →
      IsLowerSet S → A.IsInvariant S → S ∩ A.critical ⊆ {N.mk c hc} → N.mk c hc ∈ S →
      (∀ φ : X _⦋0⦌ → M, (∀ τ hτ, N.mk τ hτ ∈ S → cellCobd R M X 0 φ τ = 0) →
        ∀ σ hσ, N.mk σ hσ ∈ S → φ σ = φ c) ∧
      ∀ (n : ℕ) (φ : X _⦋n + 1⦌ → M),
        (∀ τ hτ, N.mk τ hτ ∈ S → cellCobd R M X (n + 1) φ τ = 0) →
        ∃ ψ : X _⦋n⦌ → M, (∀ σ ∈ X.degenerate n, ψ σ = 0) ∧
          ∀ σ hσ, N.mk σ hσ ∈ S → cellCobd R M X n ψ σ = φ σ := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hfin hk hlow hinv hS hcS
    by_cases hne : (S \ {N.mk c hc}).Nonempty
    · have hcmin : IsMin (N.mk c hc) := AcyclicCat.N_isMin_iff.mpr rfl
      have hlowc : IsLowerSet ({N.mk c hc} : Set X.N) := by
        rintro _ y hy rfl
        exact hcmin.eq_of_le hy
      have hinvc : A.IsInvariant {N.mk c hc} := fun x hx => by
        refine iff_of_false (fun h => ?_) fun h => ?_
        · exact hcrit.2 (Set.mem_singleton_iff.mp h ▸ PosetMatching.up_mem_upper hx)
        · exact hcrit.1 (Set.mem_singleton_iff.mp h ▸ hx)
      obtain ⟨a, ha, haS, hbS, hfree⟩ := hA.exists_freePair hinv hinvc hlowc hS
        (hfin.subset Set.sdiff_subset) hne
      obtain ⟨m, b, hb, i, hub, hab⟩ := AcyclicCat.N_covBy_iff.mp (A.covBy_up ha)
      have hinv' := hinv.diff_pair ha
      rw [hub] at hbS hfree hinv'
      -- the set without the pair
      let S' := S \ {a, N.mk b hb}
      have hlt : S'.ncard < k := by
        rw [← hk]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h =>
          (h haS.1).2 (Set.mem_insert _ _)⟩ hfin
      have hlow' : IsLowerSet S' := by
        rintro y x hxy ⟨hy, hy'⟩
        refine ⟨hlow hxy hy, ?_⟩
        rintro (rfl | hx)
        · exact hy' (hfree y hy hxy)
        · obtain rfl := Set.mem_singleton_iff.mp hx
          have hay : a ≤ y := ((A.covBy_up ha).le.trans_eq hub).trans hxy
          exact hy' (hfree y hy hay)
      have hcS' : N.mk c hc ∈ S' := by
        refine ⟨hcS, ?_⟩
        rintro (h | h)
        · exact haS.2 h.symm
        · exact hbS.2 (Set.mem_singleton_iff.mp h).symm
      obtain ⟨ih₀, ih₁⟩ := ih _ hlt S' (hfin.subset Set.sdiff_subset) rfl hlow' hinv'
        (fun x hx => hS ⟨hx.1.1, hx.2⟩) hcS'
      -- the faces of `b` other than `a` are in the smaller set
      have hface : ∀ j ≠ i, ∃ h, N.mk (X.δ j b) h ∈ S' := by
        intro j hj
        refine ⟨(AcyclicCat.facet b hb j).nonDegenerate, hlow ?_ hbS.1, ?_⟩
        · exact (AcyclicCat.N_covBy_iff.mpr ⟨m, b, hb, j, rfl, rfl⟩).le
        · rintro (h | h)
          · exact hj (Nonsingular.δ_injective b hb _ _ (nMk_eq_nMk_iff.mp (h.trans hab)))
          · have := congrArg (fun x : X.N => x.dim) (Set.mem_singleton_iff.mp h)
            change m = m + 1 at this
            omega
      have ha' : a = N.mk (X.δ i b) (AcyclicCat.facet b hb i).nonDegenerate := hab
      -- the value at `a` of a cocycle that vanishes on the smaller set
      have key : ∀ φ : X _⦋m⦌ → M, cellCobd R M X m φ b = 0 →
          (∀ σ hσ, N.mk σ hσ ∈ S' → φ σ = 0) → φ (X.δ i b) = 0 := by
        intro φ h h'
        rw [cellCobd_eq_single φ i fun j hj => let ⟨h₁, h₂⟩ := hface j hj; h' _ h₁ h₂] at h
        rw [← negOnePow_smul_negOnePow_smul (i : ℕ) (φ (X.δ i b)), h, smul_zero]
      constructor
      · intro φ hφ σ hσ hσS
        have h₀ := ih₀ φ fun τ hτ h => hφ τ hτ h.1
        by_cases hσ' : N.mk σ hσ ∈ S'
        · exact h₀ σ hσ hσ'
        · have hσa : N.mk σ hσ = a := by
            by_contra h
            refine hσ' ⟨hσS, ?_⟩
            rintro (h' | h')
            · exact h h'
            · have := congrArg (fun x : X.N => x.dim) (Set.mem_singleton_iff.mp h')
              change 0 = m + 1 at this
              omega
          obtain rfl : 0 = m := congrArg (fun x : X.N => x.dim) (hσa.trans ha')
          obtain rfl := nMk_eq_nMk_iff.mp (hσa.trans ha')
          have := key (φ - fun _ => φ c) (by
            rw [map_sub, Pi.sub_apply, cellCobd_const, hφ b hb hbS.1, sub_zero])
            fun τ hτ hτS => by rw [Pi.sub_apply, h₀ τ hτ hτS, sub_self]
          exact sub_eq_zero.mp this
      · intro n φ hφ
        obtain ⟨ψ, hψ, hψ'⟩ := ih₁ n φ fun τ hτ h => hφ τ hτ h.1
        by_cases hbn : n = m
        · -- `b` has the degree of the cochain
          subst hbn
          let ψ₁ : X _⦋n⦌ → M := Pi.single (X.δ i b)
            ((-1 : ℤ) ^ (i : ℕ) • (φ b - cellCobd R M X n ψ b))
          refine ⟨ψ + ψ₁, fun σ hσ => ?_, fun σ hσ hσS => ?_⟩
          · rw [Pi.add_apply, hψ σ hσ, zero_add]
            refine Pi.single_eq_of_ne ?_ _
            rintro rfl
            exact (AcyclicCat.facet b hb i).nonDegenerate hσ
          · rw [map_add, Pi.add_apply]
            by_cases hσb : σ = b
            · subst hσb
              rw [cellCobd_eq_single ψ₁ i fun j hj => Pi.single_eq_of_ne
                (fun h => hj (Nonsingular.δ_injective _ hb _ _ h)) _]
              change _ + _ • (Pi.single (X.δ i σ) _ : X _⦋n⦌ → M) (X.δ i σ) = _
              rw [Pi.single_eq_same, negOnePow_smul_negOnePow_smul, add_sub_cancel]
            · have hd : ¬ N.mk σ hσ = a := fun h => by
                have := congrArg (fun x : X.N => x.dim) (h.trans ha')
                change n + 1 = n at this
                omega
              rw [hψ' σ hσ ⟨hσS, ?_⟩, cellCobd_apply, Finset.sum_eq_zero, add_zero]
              · intro j _
                rw [show ψ₁ (X.δ j σ) = 0 from Pi.single_eq_of_ne (fun h => ?_) _, smul_zero]
                have hle : a ≤ N.mk σ hσ := by
                  refine le_trans (le_of_eq ?_)
                    (AcyclicCat.N_covBy_iff.mpr ⟨n, σ, hσ, j, rfl, rfl⟩).le
                  exact ha'.trans (nMk_eq_nMk_iff.mpr h.symm)
                rcases hfree _ hσS hle with h' | h'
                · exact hd h'
                · exact hσb (nMk_eq_nMk_iff.mp h')
              · rintro (h | h)
                · exact hd h
                · exact hσb (nMk_eq_nMk_iff.mp (Set.mem_singleton_iff.mp h))
        · refine ⟨ψ, hψ, fun σ hσ hσS => ?_⟩
          by_cases hσ' : N.mk σ hσ ∈ S'
          · exact hψ' σ hσ hσ'
          · have hσa : N.mk σ hσ = a := by
              by_contra h
              refine hσ' ⟨hσS, ?_⟩
              rintro (h' | h')
              · exact h h'
              · have := congrArg (fun x : X.N => x.dim) (Set.mem_singleton_iff.mp h')
                change n + 1 = m + 1 at this
                omega
            obtain rfl : n + 1 = m := congrArg (fun x : X.N => x.dim) (hσa.trans ha')
            obtain rfl := nMk_eq_nMk_iff.mp (hσa.trans ha')
            have := key (φ - cellCobd R M X n ψ) (by
              rw [map_sub, Pi.sub_apply, cellCobd_cellCobd, hφ b hb hbS.1, Pi.zero_apply, sub_zero])
              fun τ hτ hτS => by rw [Pi.sub_apply, hψ' τ hτ hτS, sub_self]
            exact (sub_eq_zero.mp this).symm
    · have hSc : ∀ {x}, x ∈ S → x = N.mk c hc := fun {x} hx => by
        by_contra h
        exact hne ⟨x, hx, h⟩
      constructor
      · intro φ _ σ hσ hσS
        rw [nMk_eq_nMk_iff.mp (hSc hσS)]
      · intro n φ _
        refine ⟨0, fun _ _ => rfl, fun σ hσ hσS => ?_⟩
        have := congrArg (fun x : X.N => x.dim) (hSc hσS)
        change n + 1 = 0 at this
        omega

/-- **Cocycles of degree zero.** Let `S` be a finite set of nondegenerate simplices of `X`, closed
under passing to faces, that is a union of pairs of an acyclic matching and of one critical vertex
`c`. A function on the vertices whose coboundary vanishes on `S` is constant on `S`. -/
theorem eq_const_of_isAcyclic (hA : A.IsAcyclic) {c : X _⦋0⦌} {hc : c ∈ X.nonDegenerate 0}
    (hcrit : N.mk c hc ∈ A.critical) {S : Set X.N} (hfin : S.Finite) (hlow : IsLowerSet S)
    (hinv : A.IsInvariant S) (hS : S ∩ A.critical ⊆ {N.mk c hc}) (hcS : N.mk c hc ∈ S)
    {φ : X _⦋0⦌ → M} (hφ : ∀ τ hτ, N.mk τ hτ ∈ S → cellCobd R M X 0 φ τ = 0) {σ : X _⦋0⦌}
    (hσ : σ ∈ X.nonDegenerate 0) (hσS : N.mk σ hσ ∈ S) : φ σ = φ c :=
  (cohomology_aux hA hcrit _ S hfin rfl hlow hinv hS hcS).1 φ hφ σ hσ hσS

/-- **Cocycles of positive degree.** Let `S` be a finite set of nondegenerate simplices of `X`,
closed under passing to faces, that is a union of pairs of an acyclic matching and of one critical
vertex. A cochain of positive degree whose coboundary vanishes on `S` agrees on `S` with the
coboundary of a cochain. -/
theorem exists_cellCobd_eq_of_isAcyclic (hA : A.IsAcyclic) {c : X _⦋0⦌}
    {hc : c ∈ X.nonDegenerate 0} (hcrit : N.mk c hc ∈ A.critical) {S : Set X.N} (hfin : S.Finite)
    (hlow : IsLowerSet S) (hinv : A.IsInvariant S) (hS : S ∩ A.critical ⊆ {N.mk c hc})
    (hcS : N.mk c hc ∈ S) {n : ℕ} {φ : X _⦋n + 1⦌ → M}
    (hφ : ∀ τ hτ, N.mk τ hτ ∈ S → cellCobd R M X (n + 1) φ τ = 0) :
    ∃ ψ : X _⦋n⦌ → M, (∀ σ ∈ X.degenerate n, ψ σ = 0) ∧
      ∀ σ hσ, N.mk σ hσ ∈ S → cellCobd R M X n ψ σ = φ σ :=
  (cohomology_aux hA hcrit _ S hfin rfl hlow hinv hS hcS).2 n φ hφ

end TopComb
