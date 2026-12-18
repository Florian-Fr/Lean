module

public import HyperplaneEOT.StrataCW
public import TopComb.Index.Dihedral.JoinCount
public import TopComb.MassPartition.WkDegree

@[expose] public section

/-!
# The top cells of the dihedral join

The top-dimensional cells of the CW structure on `(Sⁿ)^{*2}` are indexed by the dihedral
group. The cell at the identity is the region `0 < x₀ < y₀` in the join sphere.
-/

noncomputable section

open Set Topology TopComb.MassPartition
open TopComb.Hyperoctahedral (joinSphere jnK)
open HyperplaneEOT.Strata

namespace TransversalEquipartitions

attribute [local instance] HyperplaneEOT.Strata.joinCW

/-- The cells of the join of two spheres from the two-column cone stratification. -/
abbrev JoinCWCell (n q : ℕ) := RelCWComplex.cell (univ : Set (joinSphere n 2)) q

private theorem mem_cone_two_iff {n : ℕ} (z : TopComb.Dihedral.Amb n)
    (σ : Equiv.Perm (Fin 2)) (I : Fin 2 → ℕ) (S : Fin 2 → ZMod 2) :
    z ∈ cone (d := n) σ I S ↔
      LexPos (I 0) ⇑(signFlip (S 0) (z (σ 0))) ∧
      LexPos (I 1) ⇑(signFlip (S 1) (z (σ 1)) - signFlip (S 0) (z (σ 0))) := by
  change (∀ t : Fin 2, LexPos (I t) ⇑(chain σ S z ((t : ℕ) + 1) - chain σ S z t)) ↔ _
  rw [Fin.forall_fin_two]
  have h₀ : chain σ S z 1 = signFlip (S 0) (z (σ 0)) := chain_succ σ S z 0
  have h₁ : chain σ S z 2 = signFlip (S 1) (z (σ 1)) := chain_succ σ S z 1
  change (LexPos (I 0) ⇑(chain σ S z 1 - chain σ S z 0) ∧
    LexPos (I 1) ⇑(chain σ S z 2 - chain σ S z 1)) ↔ _
  rw [chain_zero, sub_zero, h₀, h₁]

private theorem lexPos_one_iff_first_pos {n : ℕ} (v : Fin (n + 1) → ℝ) :
    LexPos 1 v ↔ 0 < v 0 := by
  refine ⟨fun h => h.2 0 rfl, fun hv => ⟨fun t ht => by omega, fun t ht => ?_⟩⟩
  have ht₀ : (t : ℕ) = 0 := by omega
  have heq : t = 0 := Fin.ext ht₀
  simpa only [heq] using hv

/-- The generating top cell of Theorem 6.4 in the coordinates of Proposition 6.5. -/
theorem topCell_eq_cell₀ (n : ℕ) : topCell n 2 = TopComb.Dihedral.cell₀ n := by
  ext z
  rw [topCell, cell, mem_inter_iff, mem_cone_two_iff]
  simp only [Pi.zero_apply, signFlip_zero, Equiv.Perm.one_apply, lexPos_one_iff_first_pos,
    PiLp.sub_apply, sub_pos, joinSphere, jnK, Fin.sum_univ_two, TopComb.Dihedral.cell₀,
    TopComb.Dihedral.jn, mem_ofPred_eq]
  tauto

/-- The cell indexed by the cone of `0 < x₀ < y₀`. -/
def standardJoinCWTopCell (n : ℕ) : JoinCWCell n (2 * n + 1) := by
  have hI : IsSymbol n (fun _ : Fin 2 => 1) := isSymbol_one
  have hc := cone_mem_coneFamily (1 : Equiv.Perm (Fin 2)) (0 : Fin 2 → ZMod 2) hI
  refine ⟨cone (d := n) 1 (fun _ : Fin 2 => 1) 0, hc,
    cone_ne_zero 0 hI ⟨0, by omega⟩, ?_⟩
  rw [← coneFamily_coneDim hc, coneDim_cone _ _ hI]
  simp only [Fin.sum_univ_two]
  omega

theorem openCell_standardJoinCWTopCell (n : ℕ) :
    Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere n 2)))
      (2 * n + 1) (standardJoinCWTopCell n) = TopComb.Dihedral.cell₀ n := by
  rw [val_image_openCell_joinCW, ← topCell_eq_cell₀]
  rfl

/-- Every signed permutation of the generating sector is an open top cell. -/
theorem exists_topJoinCell (n : ℕ) (g : Wk 2) :
    ∃ i : JoinCWCell n (2 * n + 1),
      Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere n 2)))
        (2 * n + 1) i = wkAct g '' TopComb.Dihedral.cell₀ n := by
  obtain ⟨i, hi⟩ := exists_wkAct_image_openCell g _ (standardJoinCWTopCell n)
  rw [openCell_standardJoinCWTopCell] at hi
  exact ⟨i, hi.symm⟩

/-- The top cells of Theorem 6.4 are in bijection with the elements of `D₄`. -/
def topJoinCellEquiv (n : ℕ) : Wk 2 ≃ JoinCWCell n (2 * n + 1) :=
  Equiv.ofBijective (fun g => (exists_topJoinCell n g).choose) (by
    constructor
    · intro g h hgh
      have heq := congrArg
        (fun i => Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere n 2)))
          (2 * n + 1) i) hgh
      rw [(exists_topJoinCell n g).choose_spec, (exists_topJoinCell n h).choose_spec,
        ← topCell_eq_cell₀] at heq
      exact (top_cells_one_orbit (d := n) (k := 2) (by decide)).2 g h heq
    · intro i
      obtain ⟨σ, I, S, hI, -, hi, hdim⟩ := exists_symbol_openCell (2 * n + 1) i
      have hdim' : cellDim (d := n) σ I S = N₁ n 2 := by
        rw [hdim, N₁]
        push_cast
        omega
      obtain ⟨g, hg⟩ := (top_cells_one_orbit (d := n) (k := 2) (by decide)).1 σ I S hI hdim'
      refine ⟨g, RelCWComplex.openCell_congr _ (Set.image_injective.2 Subtype.val_injective ?_)⟩
      rw [(exists_topJoinCell n g).choose_spec, hi, hg, topCell_eq_cell₀])

/-- A top cell is the translate of the generating open sector by its indexing element. -/
theorem openCell_topJoinCellEquiv (n : ℕ) (g : Wk 2) :
    Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere n 2)))
      (2 * n + 1) (topJoinCellEquiv n g) = wkAct g '' TopComb.Dihedral.cell₀ n :=
  (exists_topJoinCell n g).choose_spec

/-- The dihedral CW structure has exactly eight top cells. -/
theorem card_joinCW_topCells (n : ℕ) : Nat.card (JoinCWCell n (2 * n + 1)) = 8 := by
  rw [← Nat.card_congr (topJoinCellEquiv n), Nat.card_eq_fintype_card, card_wk]
  decide

private theorem lexPos_first_eq_zero_iff {n i : ℕ} {v : Fin (n + 1) → ℝ}
    (hi : 1 ≤ i) (hv : LexPos i v) : v 0 = 0 ↔ i ≠ 1 := by
  constructor
  · intro hz heq
    subst i
    exact ((lexPos_one_iff_first_pos v).1 hv).ne' hz
  · intro hne
    exact hv.1 0 (by change 0 + 1 < i; omega)

private theorem lexPos_first_nonneg {n i : ℕ} {v : Fin (n + 1) → ℝ}
    (hi : 1 ≤ i) (hv : LexPos i v) : 0 ≤ v 0 := by
  rcases eq_or_ne i 1 with rfl | hne
  · exact ((lexPos_one_iff_first_pos v).1 hv).le
  · exact ge_of_eq ((lexPos_first_eq_zero_iff hi hv).2 hne)

private theorem firstWall_iff (x y : ℝ) :
    x * y * (x ^ 2 - y ^ 2) = 0 ↔ x = 0 ∨ y = 0 ∨ x ^ 2 = y ^ 2 := by
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

private theorem signed_firstWall_iff {n : ℕ} (z : TopComb.Dihedral.Amb n)
    (σ : Equiv.Perm (Fin 2)) (S : Fin 2 → ZMod 2) :
    let x := (signFlip (S 0) (z (σ 0))) 0
    let y := (signFlip (S 1) (z (σ 1))) 0
    x * y * (x ^ 2 - y ^ 2) = 0 ↔ z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2) = 0 := by
  dsimp only
  simp only [firstWall_iff]
  have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases hcases (σ 0) with h₀ | h₀ <;> rcases hcases (σ 1) with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · rcases zmod2_cases (S 0) with hs₀ | hs₀ <;> rcases zmod2_cases (S 1) with hs₁ | hs₁ <;>
      simp [h₀, h₁, hs₀, hs₁]
  · rcases zmod2_cases (S 0) with hs₀ | hs₀ <;> rcases zmod2_cases (S 1) with hs₁ | hs₁ <;>
      simp [h₀, h₁, hs₀, hs₁, eq_comm, or_left_comm]
  · exact (hne (h₀.trans h₁.symm)).elim

private theorem mem_joinSkeleton_iff_of_mem_stratum {n : ℕ} {z : TopComb.Dihedral.Amb n}
    {σ : Equiv.Perm (Fin 2)} {I : Fin 2 → ℕ} {S : Fin 2 → ZMod 2}
    (hI : IsSymbol n I) (hz : z ∈ cell (d := n) σ I S) :
    z ∈ TopComb.Dihedral.joinSkeleton n ↔ I 0 ≠ 1 ∨ I 1 ≠ 1 := by
  have hjoin : TopComb.Dihedral.jn z = 1 := by
    simpa only [joinSphere, jnK, Fin.sum_univ_two, TopComb.Dihedral.jn, mem_ofPred_eq] using hz.2
  have ⟨hx, hy⟩ := (mem_cone_two_iff z σ I S).1 hz.1
  let x := signFlip (S 0) (z (σ 0))
  let y := signFlip (S 1) (z (σ 1))
  have hx₀ := lexPos_first_eq_zero_iff (mem_Icc.1 (hI 0)).1 hx
  have hyx : y 0 = x 0 ↔ I 1 ≠ 1 := by
    simpa only [PiLp.sub_apply, sub_eq_zero] using
      lexPos_first_eq_zero_iff (mem_Icc.1 (hI 1)).1 hy
  have hxnonneg : 0 ≤ x 0 := lexPos_first_nonneg (mem_Icc.1 (hI 0)).1 hx
  have hxy : x 0 ≤ y 0 := sub_nonneg.mp (lexPos_first_nonneg (mem_Icc.1 (hI 1)).1 hy)
  have hyzero : y 0 = 0 → x 0 = 0 := by
    intro h
    linarith
  have hsquare : x 0 ^ 2 = y 0 ^ 2 ↔ y 0 = x 0 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h) <;> linarith
    · exact fun h => Or.inl h.symm
  have hwall : x 0 * y 0 * (x 0 ^ 2 - y 0 ^ 2) = 0 ↔
      z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2) = 0 := signed_firstWall_iff z σ S
  change (TopComb.Dihedral.jn z = 1 ∧ z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2) = 0) ↔ _
  rw [← hwall, firstWall_iff, hsquare]
  exact ⟨fun ⟨_, h⟩ => h.elim (fun hz₀ => Or.inl (hx₀.1 hz₀))
    (fun h => h.elim (fun hz₁ => Or.inl (hx₀.1 (hyzero hz₁))) (fun h => Or.inr (hyx.1 h))),
    fun h => ⟨hjoin, h.imp (fun h => hx₀.2 h) (fun h => Or.inr (hyx.2 h))⟩⟩

private theorem mem_joinSkeleton_iff_of_mem_openCell {n q : ℕ} {i : JoinCWCell n q}
    {z : TopComb.Dihedral.Amb n}
    (hz : z ∈ Subtype.val '' RelCWComplex.openCell (C := (univ : Set (joinSphere n 2))) q i) :
    z ∈ TopComb.Dihedral.joinSkeleton n ↔ q ≠ 2 * n + 1 := by
  obtain ⟨σ, I, S, hI, -, hi, hdim⟩ := exists_symbol_openCell q i
  rw [hi] at hz
  have hN : N₁ n 2 = ((2 * n + 1 : ℕ) : ℤ) := by
    rw [N₁]
    push_cast
    omega
  rw [mem_joinSkeleton_iff_of_mem_stratum hI hz, ← not_and_or,
    ← Fin.forall_fin_two (p := fun t => I t = 1),
    ← cellDim_eq_N₁_iff σ S hI, hdim, hN]
  exact_mod_cast Iff.rfl

/-- The `2n`-skeleton of the join is the union of the four walls used in Proposition 6.5. -/
theorem joinCWSkeleton_eq_joinSkeleton (n : ℕ) :
    Subtype.val ''
      (RelCWComplex.skeletonLT (univ : Set (joinSphere n 2)) (↑(2 * n + 1 : ℕ)) :
        Set (joinSphere n 2)) = TopComb.Dihedral.joinSkeleton n := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [image_iUnion]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨q, hq, i, hz⟩
    have hq' : q < 2 * n + 1 := by exact_mod_cast hq
    exact (mem_joinSkeleton_iff_of_mem_openCell hz).2 hq'.ne
  · intro hz
    have hjoin : z ∈ joinSphere n 2 := by
      simpa only [joinSphere, jnK, Fin.sum_univ_two, TopComb.Dihedral.jn, mem_ofPred_eq] using hz.1
    let p : joinSphere n 2 := ⟨z, hjoin⟩
    have hp : p ∈ ⋃ q : ℕ, ⋃ i : JoinCWCell n q,
        RelCWComplex.openCell (C := (univ : Set (joinSphere n 2))) q i := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    obtain ⟨q, i, hqp⟩ := (mem_iUnion.1 hp).imp fun _ h => mem_iUnion.1 h
    have hzi := mem_image_of_mem Subtype.val hqp
    have hneq := (mem_joinSkeleton_iff_of_mem_openCell hzi).1 hz
    have hq : q ≤ 2 * n + 1 := by
      by_contra! h
      exact (isEmpty_cell_of_lt (d := n) (k := 2) (n := q) (by omega)).false i
    refine ⟨q, ?_, i, hzi⟩
    exact_mod_cast lt_of_le_of_ne hq hneq

end TransversalEquipartitions
