module

public import TopComb.LogPath.Sparsity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A generator lower bound from Euler characteristic modulo two

For Proposition 3 of arXiv:2512.08652v2, it suffices to treat complexes
whose basis labels all have distinct birth grades. The parity of the
number of generators at each birth is an invariant of the graded
homology dimensions, by rank-nullity followed by finite inversion.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution Module
open TopComb.BigradedReduction (Grade)
open scoped Classical

namespace TopComb.LogPath

variable {X Y I J : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]
  {C : Chains X} {D : Chains Y} {d : I → ℤ} {b : I → Grade}

/-- A finite free presentation of the chain groups, recorded by basis
labels with a homological degree and birth grade. -/
def Based (C : Chains X) (d : I → ℤ) (b : I → Grade) : Prop :=
  ∀ i s, Nonempty (Basis {a // d a = i ∧ b a ≤ s} K (C.space i s))

/-- Number of cycles modulo boundaries at one grade. -/
def betti (C : Chains X) (i : ℤ) (s : Grade) :=
  finrank K (C.cycles i s ⧸ C.boundaries i s)

/-- Minimal number of basis labels, even among finite free complexes
having just the same homology dimensions. -/
def Fewest (C : Chains X) (n : ℕ) : Prop :=
  ∀ {Y J : Type} [AddCommGroup Y] [Module K Y] [Finite J] (D : Chains Y)
    (e : J → ℤ) (c : J → Grade), Based D e c → (∀ i s, betti C i s = betti D i s) →
    n ≤ Nat.card J

variable [Finite I]

theorem Based.balance (h : Based C d b) (i : ℤ) (s : Grade) :
    Nat.card {a // d a = i ∧ b a ≤ s} =
      finrank K (C.boundaries (i-1) s) + (betti C i s + finrank K (C.boundaries i s)) := by
  obtain ⟨u⟩ := h i s
  have : Module.Finite K (C.space i s) := Module.Finite.of_basis u
  have : Module.Finite K (C.cycles i s) :=
    Module.Finite.of_injective (Submodule.inclusion
      (show C.cycles i s ≤ C.space i s from inf_le_left))
      (Submodule.inclusion_injective _)
  let f := (C.d.domRestrict (C.space i s)).codRestrict (C.cycles (i-1) s)
    (fun x => ⟨C.lowers x.property,C.square _⟩)
  have hr : LinearMap.range f = C.boundaries (i-1) s := by
    ext x
    rw [LinearMap.mem_range,C.mem_boundaries,sub_add_cancel]
    exact ⟨fun ⟨v,hv⟩ => ⟨v.val,v.property,congrArg Subtype.val hv⟩,
      fun ⟨v,hv,he⟩ => ⟨⟨v,hv⟩,Subtype.ext he⟩⟩
  let e : LinearMap.ker f ≃ₗ[K] C.cycles i s :=
    { toFun := fun x => ⟨x.val.val,x.val.property,
        show C.d x.val.val = 0 from congrArg Subtype.val (LinearMap.mem_ker.mp x.property)⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,LinearMap.mem_ker.mpr
        (Subtype.ext (LinearMap.mem_ker.mp x.property.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : Fintype I := Fintype.ofFinite _
  unfold betti
  rw [Submodule.finrank_quotient_add_finrank,← hr,← e.finrank_eq,
    f.finrank_range_add_finrank_ker,finrank_eq_card_basis u,Nat.card_eq_fintype_card]

theorem shifted_sum {S : Finset ℤ} {r : ℤ → K}
    (h : ∀ i, i ∉ S → r i = 0 ∧ r (i-1) = 0) :
    ∑ i ∈ S, r (i-1) = ∑ i ∈ S, r i := by
  let U := S.image fun i => i-1
  rw [← Finset.sum_image (f := r) (show Set.InjOn (fun i : ℤ => i-1) S from
    fun _ _ _ _ e => sub_left_inj.mp e)]
  refine (Finset.sum_subset (show U ⊆ U ∪ S from Finset.subset_union_left)
    (fun i _ hi => ?_)).trans (Finset.sum_subset Finset.subset_union_right
      (fun i _ hi => (h i hi).1)).symm
  simpa using (h (i+1) (fun he => hi (Finset.mem_image.mpr ⟨i+1,he,by omega⟩))).2

theorem Based.parity (h : Based C d b) (s : Grade) {S : Finset ℤ}
    (hs : ∀ a, d a ∈ S) :
    (Nat.card {a // b a ≤ s} : K) = ∑ i ∈ S, (betti C i s : K) := by
  let : Fintype I := Fintype.ofFinite _
  let r := fun i => (finrank K (C.boundaries i s) : K)
  have hz : ∀ i, i ∉ S → r i = 0 ∧ r (i-1) = 0 := by
    intro i hi
    have hzero : Nat.card {a // d a = i ∧ b a ≤ s} = 0 := by
      have : IsEmpty {a // d a = i ∧ b a ≤ s} :=
        ⟨fun a => hi (a.property.1 ▸ hs a.val)⟩
      exact Nat.card_eq_zero.mpr (.inl inferInstance)
    rw [h.balance i s] at hzero
    unfold r
    rw [show finrank K (C.boundaries i s) = 0 by omega,
      show finrank K (C.boundaries (i-1) s) = 0 by omega,Nat.cast_zero]
    exact ⟨rfl,rfl⟩
  have he : Nat.card {a // b a ≤ s} = ∑ i ∈ S, Nat.card {a // d a = i ∧ b a ≤ s} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := d) (t := S) (fun a _ => hs a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.filter_filter,and_comm]
  rw [he,Nat.cast_sum]
  simp_rw [h.balance, Nat.cast_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shifted_sum hz,add_left_comm,twice,add_zero]

theorem parity_inversion [Finite J] (c : J → Grade)
    (he : ∀ s, (Nat.card {a // b a ≤ s} : K) = (Nat.card {a // c a ≤ s} : K)) :
    ∀ s, (Nat.card {a // b a = s} : K) = (Nat.card {a // c a = s} : K) := by
  let : Fintype I := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let S := Finset.univ.image b ∪ Finset.univ.image c
  have heq (s : Grade) :
      ∑ t ∈ (insert s S).filter (· ≤ s), (Nat.card {a // b a = t} : K) =
      ∑ t ∈ (insert s S).filter (· ≤ s), (Nat.card {a // c a = t} : K) := by
    rw [← Nat.cast_sum,← Nat.cast_sum]
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ _ b,
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ _ c]
    have hb (i : I) : b i ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ _))
    have hc (j : J) : c j ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem c (Finset.mem_univ _))
    simpa [Nat.card_eq_fintype_card,Fintype.card_subtype,hb,hc] using he s
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    let T := (insert s S).filter (· ≤ s)
    have hs : s ∈ T := by simp [T]
    have hh := heq s
    rw [← T.add_sum_erase _ hs,← T.add_sum_erase (fun t => (Nat.card {a // c a = t} : K)) hs]
      at hh
    have he' : ∑ t ∈ T.erase s, (Nat.card {a // b a = t} : K) =
        ∑ t ∈ T.erase s, (Nat.card {a // c a = t} : K) := by
      refine Finset.sum_congr rfl fun t ht => ih t ?_
      obtain ⟨hne,ht'⟩ := Finset.mem_erase.mp ht
      exact lt_of_le_of_ne (Finset.mem_filter.mp ht').2 hne
    rw [he'] at hh
    exact add_right_cancel hh

/-- Distinct birth grades force one generator at every one of these grades
in every finite free complex with the same homology dimensions. -/
theorem Based.fewest (h : Based C d b) (hb : Function.Injective b) :
    Fewest C (Nat.card I) := by
  intro Y J _ _ _ D e c hd he
  let : Fintype I := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let S := Finset.univ.image d ∪ Finset.univ.image e
  have hp (s : Grade) : (Nat.card {a // b a ≤ s} : K) = (Nat.card {a // c a ≤ s} : K) := by
    rw [h.parity s (S := S) (fun a => Finset.mem_union_left _
      (Finset.mem_image_of_mem d (Finset.mem_univ a))),
      hd.parity s (S := S) (fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem e (Finset.mem_univ a)))]
    simp only [he]
  have hex (a : I) : ∃ j, c j = b a := by
    have heq := parity_inversion c hp (b a)
    have : Unique {i // b i = b a} := ⟨⟨⟨a,rfl⟩⟩, fun i => Subtype.ext (hb i.property)⟩
    by_contra hn
    have : IsEmpty {j // c j = b a} := ⟨fun j => hn ⟨j.val,j.property⟩⟩
    rw [Nat.card_eq_one_iff_unique.mpr (by exact ⟨inferInstance,inferInstance⟩),
      (show Nat.card {j // c j = b a} = 0 from Nat.card_eq_zero.mpr (.inl inferInstance)),
      Nat.cast_one,Nat.cast_zero] at heq
    exact one_ne_zero heq
  choose f hf using hex
  exact Nat.card_le_card_of_injective f fun i j hij =>
    hb ((hf i).symm.trans ((congrArg c hij).trans (hf j)))

end TopComb.LogPath
