module

public import TopComb.BorelDiagonal.Periodic.Columns
public import TopComb.Simplicial.Homology.SetChains

/-!
# Chains of finite sets and `TopComb.SetChain`

The boundary `chainBd` on mod-two chains of finite sets is the augmented alternating face boundary
`TopComb.SetChain.bd` over `ZMod 2` (`TopComb.BorelDiagonal.chainBd_eq_setChain_bd`). A chain map in
the sense of `TopComb.SetChain` that preserves dimensions and the empty face sends every vertex to
an odd sum of vertices (`TopComb.BorelDiagonal.augmentedVertices_of_setChain`). With this, the
obstruction from column exactness is restated for `TopComb.SetChain` chain maps from a simplex with
at least `d + 2` vertices (`TopComb.BorelDiagonal.no_full_simplex_setChain_of_columns`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical

namespace TopComb.BorelDiagonal

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- The boundary `chainBd` is exactly TopComb's augmented alternating face
boundary over ZMod 2. -/
theorem chainBd_eq_setChain_bd :
    (chainBd : Chains V →ₗ[F] Chains V)=TopComb.SetChain.bd F := by
  ext s : 2
  simp [chainBd,TopComb.SetChain.bd,TopComb.SetChain.bdFace,
    TopComb.SetChain.sgn,show (-1 : F)=1 by decide,e]

theorem chainBd_vertex (v : V) : chainBd (e {v})=e (∅ : Finset V) := by
  rw [chainBd_e]
  simp

theorem chainBd_aug (z : Chains V) (hz : ∀ t ∈ z.support, t.card=1) :
    chainBd z = (∑ t ∈ z.support, z t) • e (∅ : Finset V) := by
  classical
  have hsum : z=(∑ t ∈ z.support, z t • e t) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro s hs
    simp [e]
  calc
    chainBd z = chainBd (∑ t ∈ z.support, z t • e t) := congrArg chainBd hsum
    _ = ∑ t ∈ z.support, z t • e (∅ : Finset V) := by
      rw [map_sum]
      apply sum_congr rfl
      intro t ht
      obtain ⟨v,rfl⟩ := card_eq_one.mp (hz t ht)
      rw [map_smul,chainBd_vertex]
    _ = _ := by rw [sum_smul]

/-- Actual degree-preserving augmented chain maps have odd vertex images.
No augmentation hypothesis is hidden in the target diagonal condition. -/
theorem augmentedVertices_of_setChain {a : Chains V →ₗ[F] Chains W}
    {T : Set (Finset W)}
    (ha : ∀ x, TopComb.SetChain.bd F (a x)=a (TopComb.SetChain.bd F x))
    (hgrade : ∀ s, TopComb.SetChain.supp F T s.card (a (e s)))
    (hemp : a (e ∅)=e ∅) : AugmentedVertices a := by
  intro v
  have hg : ∀ t ∈ (a (e {v})).support, t.card=1 := by
    intro t ht
    have h := (TopComb.SetChain.supp_iff F).mp (hgrade {v}) t
      (Finsupp.mem_support_iff.mp ht)
    simpa using h.2
  refine ⟨hg,?_⟩
  have h := ha (e {v})
  rw [← chainBd_eq_setChain_bd,← chainBd_eq_setChain_bd,
    chainBd_vertex,hemp,chainBd_aug _ hg] at h
  have h' := congrArg (fun x : Chains W => x ∅) h
  simpa [e] using h'

omit [LinearOrder V] [LinearOrder W] in
theorem supportedMap_of_setChain {a : Chains V →ₗ[F] Chains W} {T : Set (Finset W)}
    (hgrade : ∀ s, TopComb.SetChain.supp F T s.card (a (e s))) : SupportedMap a T := by
  intro s t ht
  exact ((TopComb.SetChain.supp_iff F).mp (hgrade s) t (Finsupp.mem_support_iff.mp ht)).1

theorem chainMap_of_setChain {a : Chains V →ₗ[F] Chains W}
    (ha : ∀ x, TopComb.SetChain.bd F (a x)=a (TopComb.SetChain.bd F x)) : IsChainMap a := by
  intro x
  simpa only [chainBd_eq_setChain_bd] using ha x

theorem source_labels [Fintype V] (d : ℕ) (hc : d+2≤Fintype.card V) :
    ∃ v a : V, ∃ B : Finset V, v ∉ B ∧ a ∉ B ∧ v ≠ a ∧ B.card=d := by
  classical
  have hpos : (univ : Finset V).Nonempty := by
    apply card_pos.mp
    simpa using (show 0<Fintype.card V by omega)
  obtain ⟨v,hv⟩ := hpos
  have hpos' : ((univ : Finset V).erase v).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hv,card_univ]
    omega
  obtain ⟨a,ha⟩ := hpos'
  have ha₁ := (mem_erase.mp ha).1
  have hcard : d≤((univ.erase v).erase a).card := by
    rw [card_erase_of_mem ha,card_erase_of_mem hv,card_univ]
    omega
  obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq hcard
  exact ⟨v,a,B,fun hh=>notMem_erase v univ (mem_erase.mp (hB hh)).2,
    fun hh=>notMem_erase a (univ.erase v) (hB hh),ha₁.symm,hBc⟩

/-- Actual TopComb SetChain formulation of the universal full-simplex
obstruction for finite simplicial targets, subject only to the stated
local-cohomology product input. -/
theorem no_full_simplex_setChain_of_columns [Fintype V] [Fintype W]
    {T : Set (Finset W)} {d : ℕ} (hd : 0<d) (hc : d+2≤Fintype.card V)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hpure : PureVertices T d)
    (hEven : EvenRidges T d) (hex : ColumnExact T d)
    {a : Chains V →ₗ[F] Chains W}
    (ha : ∀ x, TopComb.SetChain.bd F (a x)=a (TopComb.SetChain.bd F x))
    (hgrade : ∀ s, TopComb.SetChain.supp F T s.card (a (e s)))
    (hemp : a (e ∅)=e ∅) (hdis : AlmostDisjoint a) : False := by
  obtain ⟨v,b,B,hv,hb',hvb,hcB⟩ := source_labels d hc
  exact no_full_simplex_of_columns hd hT hb hpure hEven hex
    (chainMap_of_setChain ha) (supportedMap_of_setChain hgrade) hdis
    (augmentedVertices_of_setChain ha hgrade hemp) v b B hv hb' hvb hcB

end TopComb.BorelDiagonal
