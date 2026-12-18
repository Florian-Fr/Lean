module

public import TopComb.Volovikov.PrimaryLift
public import TopComb.Volovikov.PrimaryHomotopy
public import TopComb.Volovikov.PrimaryObstruction

@[expose] public section

/-!
# The single obstruction to a comparison with a two-row complex

Suppose the positive homology of an augmented projective complex `C` is
concentrated in one degree `n`, with coefficients identified by `e`.
A comparison in the direction `C ⟶ P` kills the primary obstruction upon
pullback. Injectivity on cohomology in degree `n+1` therefore supplies a
comparison in the opposite direction.
-/

noncomputable section

open CategoryTheory Limits

namespace TopComb.Volovikov

/-- For a complex with one nonzero positive homology group, reflection of
coboundaries in just one degree suffices to lift the augmentation. -/
theorem exists_chainLift_of_reflects_coboundaries {A : Type*} [Category A] [Abelian A]
    {P C : ChainComplex A ℕ} {U V : A} [∀ i, Projective (P.X i)] [∀ i, Projective (C.X i)]
    (πP : P ⟶ (ChainComplex.single₀ A).obj U) (πC : C ⟶ (ChainComplex.single₀ A).obj U)
    [QuasiIsoAt πC 0] {n : ℕ} (hn : 0 < n)
    (hC : ∀ i, 0 < i → i ≠ n → C.ExactAt i) (e : C.homology n ≅ V)
    (r : C ⟶ P) (hr : r ≫ πP = πC)
    (hinj : ∀ a : P.X (n+1) ⟶ V, P.d (n+2) (n+1) ≫ a = 0 →
      (∃ b : C.X n ⟶ V, r.f (n+1) ≫ a = C.d (n+1) n ≫ b) →
      ∃ b : P.X n ⟶ V, a = P.d (n+1) n ≫ b) :
    ∃ f : P ⟶ C, f ≫ πC = πP := by
  have hlo : ∀ i, 0 < i → i < n → C.ExactAt i := fun i hi h => hC i hi h.ne
  obtain ⟨s, hs₀, hs⟩ := exists_partial_chainLift_at n πP πC hlo
  let z := primaryCycle hn s hs
  have hz : z ≫ C.iCycles n = P.d (n+1) n ≫ s n := primaryCycle_iCycles hn s hs
  obtain ⟨b, hb⟩ := exists_primaryHomotopy_factorization πP πC n hn hlo s hs₀ hs r hr z hz
  have hc : ∃ a : P.X n ⟶ C.homology n, z ≫ C.homologyπ n = P.d (n+1) n ≫ a := by
    obtain ⟨a, ha⟩ := hinj ((z ≫ C.homologyπ n) ≫ e.hom)
      (by rw [← Category.assoc, primaryObstruction_cocycle, zero_comp])
      ⟨b ≫ e.hom, by rw [← Category.assoc, hb, Category.assoc]⟩
    refine ⟨a ≫ e.inv, ?_⟩
    rw [← cancel_mono e.hom, ha, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  obtain ⟨c, t, ht⟩ := exists_primary_correction hn s hs hc
  exact exists_chainLift_of_primary_correction n hn πP πC s hs₀ hs
    (fun i hi => hC i (by omega) hi.ne') c t ht

end TopComb.Volovikov
