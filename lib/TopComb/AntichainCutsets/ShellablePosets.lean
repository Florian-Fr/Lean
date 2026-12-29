module

public import TopComb.AntichainCutsets.EdgeLabelings
public import TopComb.CohenMacaulay.Purity
public import TopComb.SubwordComplexes.BruhatShelling
import TopComb.CohenMacaulay.Shellable

/-!
# Antichain cutsets of shellable and Cohen–Macaulay posets, and of Bruhat orders

* `isAntichainCutset_iff_of_isShellableFamily`: **in a graded shellable poset of finite height the
  antichain cutsets are exactly the level sets.** The shelling is a well-order of the maximal
  chains; the poset may be infinite.
* `isExchangeConnected_of_isCohenMacaulay`: the facets of a Cohen–Macaulay complex of finite
  dimension are joined by exchanges.
* `exists_isGrading_forall_iff_of_isCohenMacaulay`,
  `exists_isGrading_forall_iff_of_isCohenMacaulay_Icc`: the same for **Cohen–Macaulay posets**, and
  for posets in which any two elements lie in a Cohen–Macaulay interval.
* `BruhatPoset.isAntichainCutset_iff`: **the antichain cutsets of the Bruhat order of a Coxeter
  group are exactly the sets of all elements of a given length.**

## References

* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb.AntichainCutsets

variable {P : Type*} [PartialOrder P] {k : Type*} [CommRing k] [Nontrivial k]

/-! ### Shellable posets -/

/-- **Graded shellable posets are strongly connected.** The maximal chains are ordered by a
well-order as in `IsShellableFamily`. -/
theorem isStronglyConnected_of_isShellableFamily {R : Type*} [LinearOrder R]
    (hh : HasFiniteHeight P) {ρ : P → R} (hρ : IsGrading ρ)
    (h : IsShellableFamily {c : Set P | IsMaxChain (· ≤ ·) c}) : IsStronglyConnected P :=
  h.isExchangeConnected (k := (univ : Set R).ncard) fun c hc => ⟨hh.finite hc.isChain, by
    rw [← (hρ c hc).2, (injOn_of_strictMonoOn hc.isChain (hρ c hc).1).ncard_image]⟩

/-- **Graded shellable posets.** In a graded shellable poset of finite height the antichain cutsets
are exactly the level sets. A case of Proposition 3 of arXiv:1109.5705. -/
theorem isAntichainCutset_iff_of_isShellableFamily {R : Type*} [LinearOrder R]
    (hh : HasFiniteHeight P) {ρ : P → R} (hρ : IsGrading ρ)
    (h : IsShellableFamily {c : Set P | IsMaxChain (· ≤ ·) c}) {A : Set P} :
    IsAntichainCutset A ↔ IsLevelSet ρ A :=
  (isStronglyConnected_of_isShellableFamily hh hρ h).isAntichainCutset_iff hρ

/-! ### Cohen–Macaulay complexes and posets -/

/-- **Facets of Cohen–Macaulay complexes.** The facets of a Cohen–Macaulay complex of finite
dimension form an exchange connected family. -/
theorem isExchangeConnected_of_isCohenMacaulay {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (h : IsCohenMacaulay k K) {n : ℕ}
    (hn : ∀ σ ∈ K, σ.card ≤ n) :
    IsExchangeConnected {e : Set V | ∃ σ, Maximal (· ∈ K) σ ∧ (σ : Set V) = e} := by
  obtain ⟨d, hd⟩ := h.exists_isPure hn
  have hcard {σ : Finset V} (hσ : Maximal (· ∈ K) σ) : σ.card = d + 1 := by
    obtain ⟨τ, hτ, hστ, hτd⟩ := PreAbstractSimplicialComplex.isPure_iff.1 hd σ hσ.1
    exact hσ.eq_of_le hτ hστ ▸ hτd
  have hmax {σ : Finset V} (hσ : σ ∈ K) (hσd : σ.card = d + 1) : Maximal (· ∈ K) σ := by
    obtain ⟨τ, hστ, hτ⟩ := exists_maximal_of_card_le hn hσ
    rwa [Finset.eq_of_subset_of_card_le hστ (by rw [hcard hτ, hσd])]
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  have hστ := h.facet_reachable hd hσ.1 hτ.1 (hcard hσ) (hcard hτ)
  clear hτ
  induction hστ with
  | refl => exact .refl
  | @tail α β _ hαβ ih =>
    obtain ⟨hα, hβ, hαd, hβd, hle⟩ := hαβ
    by_cases e : α = β
    · exact e ▸ ih
    refine ih.tail ⟨⟨α, hmax hα hαd, rfl⟩, ⟨β, hmax hβ hβd, rfl⟩, ?_⟩
    have h₁ := Finset.card_sdiff_add_card_inter α β
    have h₂ := Finset.card_sdiff_add_card_inter β α
    have h₃ : (α \ β).card ≠ 0 := fun h => e (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)) (by omega))
    rw [Finset.inter_comm] at h₂
    rw [← Finset.coe_symmDiff, ncard_coe_finset, symmDiff_def,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    omega

/-- **Cohen–Macaulay posets are strongly connected**, if they have finite height. -/
theorem isStronglyConnected_of_isCohenMacaulay [DecidableEq P] (hh : HasFiniteHeight P)
    (h : IsCohenMacaulay k (orderComplex P).toPreAbstractSimplicialComplex) :
    IsStronglyConnected P := by
  rcases isEmpty_or_nonempty P with hP | hP
  · intro c _ d _
    rw [show c = d from Set.ext fun x => hP.elim x]
  obtain ⟨n, hn⟩ := id hh
  have := isExchangeConnected_of_isCohenMacaulay h (n := n + 1) fun σ hσ =>
    hn σ (mem_orderComplex_iff.1 hσ).2
  rw [IsStronglyConnected]
  convert this using 1
  ext c
  constructor
  · intro hc
    have hfin := hh.finite hc.isChain
    refine ⟨hfin.toFinset, ⟨mem_orderComplex_iff.2 ⟨?_, by simpa using hc.isChain⟩,
      fun τ hτ hle x hx => ?_⟩, by simp⟩
    · simpa using hc.nonempty_iff.1 hP
    · rw [hfin.mem_toFinset, hc.2 (mem_orderComplex_iff.1 hτ).2 fun y hy =>
        hle (hfin.mem_toFinset.2 hy)]
      exact hx
  · rintro ⟨σ, hσ, rfl⟩
    refine isMaxChain_iff_forall.2 ⟨(mem_orderComplex_iff.1 hσ.1).2, fun x hx => ?_⟩
    refine hσ.2 (mem_orderComplex_iff.2 ⟨Finset.insert_nonempty x σ, ?_⟩)
      (Finset.subset_insert x σ) (Finset.mem_insert_self x σ)
    rw [Finset.coe_insert]
    exact (mem_orderComplex_iff.1 hσ.1).2.insert fun y hy _ => hx y hy

/-- **Cohen–Macaulay posets.** A poset of finite height that is Cohen–Macaulay over a nontrivial
commutative ring has a grading with values in a set of integers, and its antichain cutsets are
exactly the level sets. Corollary 18 of arXiv:1109.5705. -/
theorem exists_isGrading_forall_iff_of_isCohenMacaulay [DecidableEq P] (hh : HasFiniteHeight P)
    (h : IsCohenMacaulay k (orderComplex P).toPreAbstractSimplicialComplex) :
    ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ ∧ ∀ A : Set P, IsAntichainCutset A ↔ IsLevelSet ρ A :=
  (isStronglyConnected_of_isCohenMacaulay hh h).exists_isGrading_forall_iff
    (isDiscretePoset_of_hasFiniteHeight fun a b _ => hh.icc a b)

/-- **Pairwise-locally Cohen–Macaulay posets.** If any two elements lie in an interval that has
finite height and is Cohen–Macaulay, there is a grading with values in a set of integers, and the
antichain cutsets are exactly the level sets. Corollary 18 of arXiv:1109.5705. -/
theorem exists_isGrading_forall_iff_of_isCohenMacaulay_Icc [DecidableEq P]
    (h : ∀ x y : P, ∃ a b, x ∈ Icc a b ∧ y ∈ Icc a b ∧ HasFiniteHeight (Icc a b) ∧
      IsCohenMacaulay k (orderComplex (Icc a b)).toPreAbstractSimplicialComplex) :
    ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ ∧
      ∀ A : Set P, IsAntichainCutset A ↔ IsLevelSet ρ A := by
  refine IsPairwiseLocallyStronglyConnected.exists_isGrading_forall_iff (fun x y => ?_)
    (isDiscretePoset_of_exists_finite fun x y hxy => ?_)
  · obtain ⟨a, b, hx, hy, hh, h'⟩ := h x y
    exact ⟨a, b, hx, hy, isStronglyConnected_of_isCohenMacaulay hh h'⟩
  · obtain ⟨a, b, hx, hy, hh, -⟩ := h x y
    obtain ⟨c, hc, -⟩ := exists_maxChainsIn_pair hxy (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
    have hc' : c ⊆ Icc a b := hc.1.trans (Icc_subset_Icc hx.1 hy.2)
    have := hh.finite (hc.2.1.preimage_embedding (OrderEmbedding.subtype (· ∈ Icc a b)))
    exact ⟨c, hc, inter_eq_right.2 hc' ▸ Subtype.image_preimage_coe (Icc a b) c ▸ this.image _⟩

/-! ### Bruhat orders -/

namespace BruhatPoset

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open TopComb.BruhatPoset

/-- Open intervals of the Bruhat order with two elements `u < v` are connected. -/
theorem isConnectedPoset_Ioo {x y : BruhatPoset cs} (h : ∃ u ∈ Ioo x y, ∃ v ∈ Ioo x y, u < v) :
    IsConnectedPoset (Ioo x y) := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have h₁ := length_strictMono hu.1
  have h₂ := length_strictMono huv
  have h₃ := length_strictMono hv.2
  have hCM := isCohenMacaulay_of_isShellable (R := ℤ) (AbstractSimplicialComplex.isShellable_def _ _
    |>.1 (isShellable_orderComplex_Ioo (d := cs.length (val y) - cs.length (val x) - 2)
      (hu.1.trans hu.2).le (by omega)))
  have hpair {p q : Ioo x y} (hpq : p ≤ q) :
      {p, q} ∈ (orderComplex (Ioo x y)).toPreAbstractSimplicialComplex :=
    mem_orderComplex_iff.2 ⟨Finset.insert_nonempty _ _, by simpa using IsChain.pair hpq⟩
  have hne : (⟨u, hu⟩ : Ioo x y) ≠ ⟨v, hv⟩ := fun e => huv.ne (congrArg Subtype.val e)
  have hac := (hCM.isAcyclicBelow (hpair (p := ⟨u, hu⟩) (q := ⟨v, hv⟩) huv.le)).mono
    (Finset.card_pair hne).ge
  intro p q
  refine (hac.reflTransGen (v := p) (w := q) (by simp) (by simp)).lift id fun s t hst => ?_
  exact (mem_orderComplex_iff.1 hst).2.total (by simp) (by simp)

/-- **Bruhat orders** of Coxeter groups are pairwise-locally strongly connected. -/
theorem isPairwiseLocallyStronglyConnected (cs : CoxeterSystem M W) :
    IsPairwiseLocallyStronglyConnected (BruhatPoset cs) := by
  refine isPairwiseLocallyStronglyConnected_of_isLocallyStronglyConnected (fun a b _ =>
    isStronglyConnected_Icc_of_isConnectedPoset
      (hasFiniteHeight_Icc_of_strictMono (r := fun u => cs.length (val u))
        (fun _ _ => length_strictMono) a b) fun _ _ _ _ => isConnectedPoset_Ioo)
    (fun x y => ⟨⊥, bot_le, bot_le⟩) fun x y => ?_
  obtain ⟨σ, -, hσ⟩ := cs.exists_isReduced (val x)
  obtain ⟨τ, -, hτ⟩ := cs.exists_isReduced (val y)
  exact ⟨of cs (cs.demazureProd (σ ++ τ)),
    cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.2
      ⟨σ, List.sublist_append_left _ _, hσ.symm⟩,
    cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.2
      ⟨τ, List.sublist_append_right _ _, hτ.symm⟩⟩

/-- **Antichain cutsets of Bruhat orders.** The antichain cutsets of the Bruhat order of a Coxeter
group are exactly the nonempty sets of all elements of a given length. A case of Proposition 3 of
arXiv:1109.5705. -/
theorem isAntichainCutset_iff {A : Set (BruhatPoset cs)} :
    IsAntichainCutset A ↔
      ∃ w : BruhatPoset cs, A = {v | cs.length (val v) = cs.length (val w)} :=
  (isPairwiseLocallyStronglyConnected cs).isAntichainCutset_iff_of_covBy
    (fun _ _ => length_strictMono) fun _ _ h => (covBy_iff.1 h).2.symm

end BruhatPoset

end TopComb.AntichainCutsets
