module

public import TopComb.Simplicial.Homology.FlagVanishing
public import TopComb.Simplicial.Homology.BlockJoin
public import Mathlib.Data.ZMod.Basic

/-!
# Boundaries of simplices as homological minors: the chains

Chains are the augmented ordered simplicial chains `TopComb.SetChain` with coefficients in
`ZMod 2`: a face with `n` vertices has degree `n`, and the empty face generates the augmentation.
Let `z` be a nonzero cycle supported on faces with `n` vertices of a complex `S`, let `σ` be a
face with `z σ ≠ 0`, and let `a ∈ σ`. This file constructs the chains that are the images of the
faces of the boundary of a simplex on `σ` and one more vertex under a chain map to `S`.

## Main definitions

* `TopComb.BoundaryMinor.cut`: the coefficients of `z` on the faces `I ∪ T` with `T` disjoint from
  `σ`, as a chain in `T`.
* `TopComb.BoundaryMinor.adjoin`: the join with a face.
* `TopComb.BoundaryMinor.B`, `TopComb.BoundaryMinor.carrierMap`,
  `TopComb.BoundaryMinor.carrierChain`: the chains assigned to the faces of a join, and fillings in
  acyclic carriers.
* `TopComb.BoundaryMinor.fSimple`, `TopComb.BoundaryMinor.fMixed`: the images of the faces through
  the new vertex.

## Main results

* `TopComb.BoundaryMinor.cut_bd`, `TopComb.BoundaryMinor.bd_B`, `TopComb.BoundaryMinor.fSimple_bd`,
  `TopComb.BoundaryMinor.fMixed_bd`: the boundary formulas.
* `TopComb.BoundaryMinor.fSimple_support`, `TopComb.BoundaryMinor.fMixed_support`: the supports.
-/

@[expose] public section

noncomputable section

open Finset Finsupp
open TopComb.SetChain

namespace TopComb.BoundaryMinor

/-- The coefficient field `ZMod 2`. -/
abbrev F := ZMod 2

/-- The augmented chains with coefficients in `ZMod 2`. -/
abbrev Ch (α : Type*) := Finset α →₀ F

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The elementary chain of a face. -/
def e (s : Finset α) : Ch α := single s 1

theorem neg_one_F : (-1 : F) = 1 := by decide

omit [Fintype α] in
@[simp] theorem sgn_F (s : Finset α) (v : α) : sgn F s v = 1 := by
  simp [sgn]

@[simp] theorem add_self_chain {β : Type*} (c : Ch β) : c + c = 0 := by
  ext s
  simp only [Finsupp.add_apply, Finsupp.zero_apply]
  rw [← two_mul]
  have h : (2 : F) = 0 := by decide
  simp [h]

omit [Fintype α] in
theorem bd_e (s : Finset α) : bd F (e s) = ∑ v ∈ s, e (s.erase v) := by
  simp [e, bd_single_one, bdFace]

theorem bd_coeff (c : Ch α) (t : Finset α) :
    bd F c t = ∑ v ∈ univ \ t, c (insert v t) := by
  simp [bd_apply]

/-- The chain whose coefficient on a face `T` disjoint from `σ` is the coefficient of `z` on
`I ∪ T`, and zero on the faces that meet `σ`. -/
def cut (σ I : Finset α) (z : Ch α) : Ch α :=
  Finsupp.equivFunOnFinite.symm fun T =>
    if Disjoint T σ then z (I ∪ T) else 0

@[simp] theorem cut_apply (σ I : Finset α) (z : Ch α) (T : Finset α) :
    cut σ I z T = if Disjoint T σ then z (I ∪ T) else 0 := rfl

theorem cut_support {σ I : Finset α} {z : Ch α} {T : Finset α}
    (h : cut σ I z T ≠ 0) : Disjoint T σ ∧ z (I ∪ T) ≠ 0 := by
  rw [cut_apply] at h
  split_ifs at h with hd
  · exact ⟨hd,h⟩
  · exact (h rfl).elim

theorem cut_top {S : Set (Finset α)} {n : ℕ} {σ : Finset α} {z : Ch α}
    (hz : supp F S n z) (hσ : σ.card = n) (hcoeff : z σ ≠ 0) :
    cut σ σ z = e ∅ := by
  ext T
  by_cases h : Disjoint T σ
  · rw [cut_apply, ite_eq_left h]
    by_cases hT : T = ∅
    · subst T
      simp only [union_empty, e, single_eq_same]
      exact (by decide : ∀ x : F, x ≠ 0 → x = 1) _ hcoeff
    · have hz0 : z (σ ∪ T) = 0 := by
        by_contra hh
        have hcard := ((supp_iff F).mp hz _ hh).2
        rw [card_union_of_disjoint h.symm, hσ] at hcard
        have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
        omega
      simp [hz0, e, hT]
  · rw [cut_apply, ite_eq_right h]
    have hT : T ≠ ∅ := fun ht => h (by simp [ht])
    simp [e, hT]

theorem cut_bd {σ I : Finset α} {z : Ch α} (hI : I ⊆ σ) (hz : bd F z = 0) :
    bd F (cut σ I z) = ∑ v ∈ σ \ I, cut σ (insert v I) z := by
  classical
  ext T
  rw [bd_coeff, Finset.sum_apply']
  by_cases hT : Disjoint T σ
  · have hd : Disjoint I T := Disjoint.mono_left hI hT.symm
    have hsplit : (univ : Finset α) \ (I ∪ T) = (univ \ (σ ∪ T)) ∪ (σ \ I) := by
      ext v
      simp only [mem_sdiff, mem_union, mem_univ, true_and]
      constructor
      · rintro hn
        by_cases hvσ : v ∈ σ
        · exact Or.inr ⟨hvσ, fun hi => hn (Or.inl hi)⟩
        · exact Or.inl (fun hh => hh.elim hvσ (fun ht => hn (Or.inr ht)))
      · rintro (hn | ⟨hvσ, hnI⟩)
        · exact fun hv => hn (hv.elim (fun hi => Or.inl (hI hi)) Or.inr)
        · intro hv
          exact hv.elim hnI (fun ht => disjoint_left.mp hT ht hvσ)
    have hdisj : Disjoint ((univ : Finset α) \ (σ ∪ T)) (σ \ I) := by
      rw [disjoint_left]
      intro v hv hv'
      exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_sdiff.mp hv').1)
    have hzero := congrArg (fun c : Ch α => c (I ∪ T)) hz
    simp only [bd_coeff, Finsupp.zero_apply] at hzero
    rw [hsplit, sum_union hdisj] at hzero
    have hfirst : (∑ v ∈ univ \ T, cut σ I z (insert v T)) =
        ∑ v ∈ univ \ (σ ∪ T), z (insert v (I ∪ T)) := by
      have hsub : ((univ : Finset α) \ (σ ∪ T)) ⊆ univ \ T := by
        intro v hv
        simp only [mem_sdiff, mem_univ, true_and, mem_union] at hv ⊢
        exact fun h => hv (Or.inr h)
      rw [← Finset.sum_subset hsub]
      · apply sum_congr rfl
        intro v hv
        have hnσ : v ∉ σ := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
        have hd' : Disjoint (insert v T) σ := Finset.disjoint_insert_left.mpr ⟨hnσ,hT⟩
        rw [cut_apply, ite_eq_left hd', Finset.union_insert]
      · intro v hv hn
        have hvσ : v ∈ σ := by
          by_contra h
          exact hn (mem_sdiff.mpr ⟨mem_univ _, fun h' =>
            (mem_union.mp h').elim h (mem_sdiff.mp hv).2⟩)
        have hd' : ¬ Disjoint (insert v T) σ := fun hd' =>
          disjoint_left.mp hd' (mem_insert_self _ _) hvσ
        simp [cut_apply, hd']
    rw [hfirst]
    simp_rw [cut_apply, ite_eq_left hT, insert_union]
    apply (by decide : ∀ x y : F, x + y = 0 → x = y) _ _ hzero
  · have hn : ∀ v : α, ¬ Disjoint (insert v T) σ := fun v hd =>
      hT (Disjoint.mono_left (subset_insert _ _) hd)
    simp_rw [cut_apply, ite_eq_right (hn _), ite_eq_right hT]
    simp



/-- Adjoin the indicated face to every simplex in a chain. Its boundary is computed only when the
supports of the two factors are disjoint. -/
def adjoin (R : Finset α) : Ch α →ₗ[F] Ch α :=
  bjoin F (e R)

omit [Fintype α] in
@[simp] theorem adjoin_e (R T : Finset α) : adjoin R (e T) = e (R ∪ T) := by
  simp [adjoin, e, bjoin_single_single]

omit [Fintype α] in
theorem adjoin_comp (R T : Finset α) (c : Ch α) :
    adjoin R (adjoin T c) = adjoin (R ∪ T) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single s a =>
    rw [show single s a = a • e s by simp [e, smul_single]]
    simp only [map_smul, adjoin_e, union_assoc]

omit [Fintype α] in
theorem adjoin_empty (c : Ch α) : adjoin ∅ c = c := bjoin_empty_left F c

omit [Fintype α] in
theorem adjoin_support {R : Finset α} {c : Ch α} {u : Finset α}
    (h : adjoin R c u ≠ 0) : ∃ t, c t ≠ 0 ∧ u = R ∪ t := by
  obtain ⟨s,t,hs,ht,heq⟩ := exists_of_bjoin_ne_zero (R := F) h
  have hR : s = R := by
    by_contra hn
    exact hs (by simp [e, Ne.symm hn])
  exact ⟨t,ht,by simpa [hR] using heq.symm⟩

omit [Fintype α] in
theorem bd_adjoin_e {R T : Finset α} (h : Disjoint R T) :
    bd F (adjoin R (e T)) = (∑ v ∈ R, adjoin (R.erase v) (e T)) +
      adjoin R (bd F (e T)) := by
  simp only [adjoin_e, bd_e, sum_union h, map_sum]
  congr 1
  · apply sum_congr rfl
    intro v hv
    rw [erase_union_distrib, erase_eq_of_notMem (Finset.disjoint_left.mp h hv)]
  · apply sum_congr rfl
    intro v hv
    rw [erase_union_distrib, erase_eq_of_notMem (Finset.disjoint_right.mp h hv)]

omit [Fintype α] in
theorem bd_adjoin {R : Finset α} {c : Ch α}
    (h : ∀ t, c t ≠ 0 → Disjoint R t) :
    bd F (adjoin R c) = (∑ v ∈ R, adjoin (R.erase v) c) + adjoin R (bd F c) := by
  have hc : c = ∑ t ∈ c.support, c t • e t := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum, e, smul_single]
  conv_lhs => rw [hc]
  conv_rhs =>
    rw [hc]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm (s := R) (t := c.support)]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [bd_adjoin_e (h _ (mem_support_iff.mp ht)), smul_add, Finset.smul_sum]

theorem cut_support_disjoint {σ I R : Finset α} {z : Ch α} (hR : R ⊆ σ) :
    ∀ t, cut σ I z t ≠ 0 → Disjoint R t := by
  intro t ht
  exact Disjoint.mono_left hR (cut_support ht).1.symm

theorem bd_cut_erase {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0)
    (htop : cut σ σ z = e ∅) :
    bd F (cut σ (σ.erase a) z) = e ∅ := by
  rw [cut_bd (erase_subset _ _) hz]
  have hs : σ \ σ.erase a = {a} := by
    ext v
    simp only [mem_sdiff, mem_erase, mem_singleton]
    by_cases hv : v = a <;> simp_all
  simp [hs, insert_erase ha, htop]

/-- Coefficients on the deleted join are mapped to these chains. -/
def B (σ : Finset α) (a : α) (z : Ch α) (J : Finset α) : Ch α :=
  cut σ (σ \ insert a J) z + adjoin {a} (cut σ (σ \ J) z)

theorem B_empty {σ : Finset α} {a : α} {z : Ch α}
    (htop : cut σ σ z = e ∅) :
    B σ a z ∅ = cut σ (σ.erase a) z + e {a} := by
  have hs : σ \ ({a} : Finset α) = σ.erase a := by ext; simp [and_comm]
  simp [B, hs, htop]

theorem bd_B {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) {J : Finset α} (hJ : J ⊆ σ.erase a)
    (hz : bd F z = 0) :
    bd F (B σ a z J) = ∑ j ∈ J, B σ a z (J.erase j) := by
  have hJσ : J ⊆ σ := hJ.trans (erase_subset _ _)
  have hna : a ∉ J := fun h => notMem_erase _ _ (hJ h)
  have hins : insert a J ⊆ σ := insert_subset_iff.mpr ⟨ha,hJσ⟩
  have hd : ∀ t, cut σ (σ \ J) z t ≠ 0 → Disjoint ({a} : Finset α) t :=
    cut_support_disjoint (singleton_subset_iff.mpr ha)
  simp only [B, map_add]
  rw [cut_bd sdiff_subset hz, bd_adjoin hd, cut_bd sdiff_subset hz]
  have hs1 : σ \ (σ \ insert a J) = insert a J := by
    rw [Finset.sdiff_sdiff_eq_self hins]
  have hs2 : σ \ (σ \ J) = J := by rw [Finset.sdiff_sdiff_eq_self hJσ]
  rw [hs1, hs2, sum_insert hna]
  simp only [sum_singleton, erase_singleton, adjoin_empty, map_sum]
  have hA : insert a (σ \ insert a J) = σ \ J := by
    ext v
    simp only [mem_insert, mem_sdiff]
    constructor
    · rintro (rfl | ⟨hv,hn⟩)
      · exact ⟨ha,hna⟩
      · exact ⟨hv, fun hj => hn (Or.inr hj)⟩
    · rintro ⟨hv,hn⟩
      by_cases hva : v = a
      · exact Or.inl hva
      · exact Or.inr ⟨hv,fun h => h.elim hva hn⟩
  have hB : ∀ j ∈ J, insert j (σ \ insert a J) = σ \ insert a (J.erase j) := by
    intro j hj
    have hja : j ≠ a := fun h => hna (h ▸ hj)
    ext v
    simp only [mem_insert, mem_sdiff, mem_erase]
    have hjσ := hJσ hj
    by_cases hvj : v = j <;> by_cases hva : v = a <;> simp_all
  have hC : ∀ j ∈ J, insert j (σ \ J) = σ \ J.erase j := by
    intro j hj
    ext v
    simp only [mem_insert, mem_sdiff, mem_erase]
    have hjσ := hJσ hj
    by_cases hvj : v = j <;> simp_all
  rw [hA]
  rw [show (∑ x ∈ J, cut σ (insert x (σ \ insert a J)) z) =
      ∑ x ∈ J, cut σ (σ \ insert a (J.erase x)) z by
        apply sum_congr rfl; intro j hj; rw [hB _ hj]]
  rw [show (∑ x ∈ J, adjoin {a} (cut σ (insert x (σ \ J)) z)) =
      ∑ x ∈ J, adjoin {a} (cut σ (σ \ J.erase x) z) by
        apply sum_congr rfl; intro j hj; rw [hC _ hj]]
  rw [Finset.sum_add_distrib]
  abel_nf
  simp [two_zsmul]



/-! The auxiliary chains are produced by acyclic carriers in the signed join. -/

omit [Fintype α] in
theorem bd_e_jf (R J : Finset α) :
    bd F (e (jf R J)) = (∑ v ∈ R, e (jf (R.erase v) J)) +
      ∑ v ∈ J, e (jf R (J.erase v)) := by
  have hd : Disjoint (R.map ipE) (J.map imE) := by
    rw [disjoint_left]
    intro v hR hJ
    obtain ⟨r,_,hr⟩ := mem_map.mp hR
    obtain ⟨j,_,hj⟩ := mem_map.mp hJ
    exact ip_ne_im r j (hr.trans hj.symm)
  rw [bd_e]
  unfold jf
  rw [sum_union hd, sum_map, sum_map]
  congr 1
  · apply sum_congr rfl
    intro v hv
    change e ((jf R J).erase (ip v)) = e (jf (R.erase v) J)
    apply congrArg e
    ext x
    rcases lex_cases x with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp [mem_erase,ip_injective.eq_iff]
    · simp [mem_erase,im_ne_ip]
  · apply sum_congr rfl
    intro v hv
    change e ((jf R J).erase (im v)) = e (jf R (J.erase v))
    apply congrArg e
    ext x
    rcases lex_cases x with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp [mem_erase,ip_ne_im]
    · simp [mem_erase,im_injective.eq_iff]

/-- The faces `(R, J)` of the join with `R ⊆ T`, `J ⊆ W` and `R`, `J` disjoint. -/
def carrier (W T : Finset α) : Set (Finset (α ⊕ₗ α)) :=
  {u | pl u ⊆ T ∧ mi u ⊆ W ∧ Disjoint (pl u) (mi u)}

theorem carrier_mono {W T T' : Finset α} (h : T ⊆ T') : carrier W T ⊆ carrier W T' := by
  rintro u ⟨hu,hw,hd⟩
  exact ⟨hu.trans h,hw,hd⟩

theorem carrier_jf {W T R J : Finset α} :
    jf R J ∈ carrier W T ↔ R ⊆ T ∧ J ⊆ W ∧ Disjoint R J := by
  simp [carrier]

theorem carrier_cone {W T : Finset α} (h : T ⊂ W) (n : ℕ) :
    Acyc F (carrier W T) n := by
  have hex : ∃ j ∈ W, j ∉ T := by
    by_contra hh
    push Not at hh
    exact (Finset.ssubset_iff_subset_ne.mp h).2 (Subset.antisymm h.le hh)
  obtain ⟨j,hj,hjt⟩ := hex
  apply acyc_of_cone F (v := im j)
  intro u hu
  rw [← jf_pl_mi u, insert_im_jf]
  rw [← jf_pl_mi u, carrier_jf] at hu
  rw [carrier_jf]
  exact ⟨hu.1, insert_subset_iff.mpr ⟨hj,hu.2.1⟩,
    disjoint_insert_right.mpr ⟨fun hh => hjt (hu.1 hh),hu.2.2⟩⟩

omit [Fintype α] in
theorem double_erase_sum {β : Type*} (T : Finset α) (c : Finset α → Ch β) :
    (∑ v ∈ T, ∑ w ∈ T.erase v, c ((T.erase v).erase w)) = 0 := by
  rw [sum_sigma', ← sum_bij (s := T.offDiag)
    (fun x _ => (⟨x.1, x.2⟩ : (_ : α) × α)) ?_ ?_ ?_ (fun _ _ => rfl)]
  · refine sum_involution (fun x _ => (x.2,x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [erase_right_comm, add_self_chain]
    · intro x hx _ h
      exact (mem_offDiag.mp hx).2.2 (congrArg Prod.fst h).symm
    · intro x hx
      exact mem_offDiag.mpr ⟨(mem_offDiag.mp hx).2.1,(mem_offDiag.mp hx).1,
        (mem_offDiag.mp hx).2.2.symm⟩
    · intro x _; rfl
  · intro x hx
    simp only [mem_offDiag] at hx
    exact mem_sigma.mpr ⟨hx.1, mem_erase.mpr ⟨hx.2.2.symm,hx.2.1⟩⟩
  · intro x _ y _ h
    simp only [Sigma.mk.injEq,heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    obtain ⟨hne,hm⟩ := mem_erase.mp h2
    exact ⟨(x.1,x.2),mem_offDiag.mpr ⟨h1,hm,hne.symm⟩,rfl⟩

/-- Choose a filling from the indicated carrier if one exists. -/
def chooseFill (S : Set (Finset (α ⊕ₗ α))) (n : ℕ)
    (u : Ch (α ⊕ₗ α)) : Ch (α ⊕ₗ α) := by
  classical
  exact if h : ∃ y, supp F S (n+1) y ∧ bd F y = u then Classical.choose h else 0

omit [Fintype α] in
theorem chooseFill_spec {S : Set (Finset (α ⊕ₗ α))} {n : ℕ}
    {u : Ch (α ⊕ₗ α)} (h : ∃ y, supp F S (n+1) y ∧ bd F y = u) :
    supp F S (n+1) (chooseFill S n u) ∧ bd F (chooseFill S n u) = u := by
  classical
  simp only [chooseFill, dite_eq_left h]
  exact Classical.choose_spec h

/-- Fillings in the carriers, by induction on the proper subsets of `W`: the choices on smaller
faces are made once and then reused for every boundary. -/
def carrierChain (W T : Finset α) : Ch (α ⊕ₗ α) :=
  chooseFill (carrier W T) T.card
    (e (jf T ∅) + ∑ v ∈ T.attach, carrierChain W (T.erase v.1))
termination_by T.card
decreasing_by exact card_lt_card (erase_ssubset v.property)

theorem carrierChain_eq (W T : Finset α) :
    carrierChain W T = chooseFill (carrier W T) T.card
    (e (jf T ∅) + ∑ v ∈ T, carrierChain W (T.erase v)) := by
  rw [carrierChain]
  congr 2
  exact sum_attach T (fun v => carrierChain W (T.erase v))

theorem carrierChain_spec {W T : Finset α} (h : T ⊂ W) :
    supp F (carrier W T) (T.card+1) (carrierChain W T) ∧
    bd F (carrierChain W T) = e (jf T ∅) + ∑ v ∈ T, carrierChain W (T.erase v) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hih : ∀ v ∈ T,
        supp F (carrier W (T.erase v)) ((T.erase v).card+1) (carrierChain W (T.erase v)) ∧
        bd F (carrierChain W (T.erase v)) = e (jf (T.erase v) ∅) +
          ∑ w ∈ T.erase v, carrierChain W ((T.erase v).erase w) := by
      intro v hv
      exact ih _ (erase_ssubset hv) ((erase_ssubset hv).trans h)
    rw [carrierChain_eq]
    apply chooseFill_spec
    apply carrier_cone h T.card
    · apply supp_add F
      · rw [supp_iff]
        intro u hu
        have heq : u = jf T ∅ := by by_contra hn; exact hu (by simp [e,Ne.symm hn])
        subst u
        simp [carrier_jf,card_jf]
      · exact Submodule.sum_mem _ fun v hv => by
          have hh := supp_mono F (carrier_mono (W := W) (erase_subset v T)) (hih v hv).1
          rwa [show (T.erase v).card+1 = T.card by
            rw [card_erase_of_mem hv]; have := card_pos.mpr ⟨v,hv⟩; omega] at hh
    · simp only [map_add,map_sum,bd_e_jf,sum_empty,add_zero]
      have heq : (∑ v ∈ T, bd F (carrierChain W (T.erase v))) =
          ∑ v ∈ T, (e (jf (T.erase v) ∅) +
            ∑ w ∈ T.erase v, carrierChain W ((T.erase v).erase w)) := by
        apply sum_congr rfl
        exact fun v hv => (hih v hv).2
      rw [heq,sum_add_distrib,double_erase_sum,add_zero,add_self_chain]



/-- Support and dimension of a cut followed by adjoining a subface. -/
theorem cut_adjoin_support {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {σ P R : Finset α} {z : Ch α} (hz : supp F S σ.card z)
    (hP : P ⊆ σ) (hR : R ⊆ σ \ P)
    {u : Finset α} (hu : adjoin R (cut σ (σ \ P) z) u ≠ 0) :
    u ∈ S ∧ u.card = R.card + P.card ∧ u ∩ σ ⊆ R := by
  obtain ⟨t,ht,rfl⟩ := adjoin_support hu
  obtain ⟨hdisj,hz'⟩ := cut_support ht
  have hRσ : R ⊆ σ := hR.trans sdiff_subset
  have hIσ : σ \ P ⊆ σ := sdiff_subset
  have hdisj' : Disjoint (σ \ P) t := Disjoint.mono_left hIσ hdisj.symm
  have hdisjR : Disjoint R t := Disjoint.mono_left hRσ hdisj.symm
  obtain ⟨hs,hcard⟩ := (supp_iff F).mp hz _ hz'
  rw [card_union_of_disjoint hdisj',card_sdiff_of_subset hP] at hcard
  refine ⟨hS _ hs _ (union_subset_union hR (Subset.refl _)), ?_, ?_⟩
  · rw [card_union_of_disjoint hdisjR]
    have hle := card_le_card hP
    omega
  · intro v hv
    obtain ⟨hv,hvσ⟩ := mem_inter.mp hv
    exact (mem_union.mp hv).elim id (fun h => (disjoint_left.mp hdisj h hvσ).elim)

theorem B_disjoint {σ : Finset α} {a : α} {z : Ch α} {J R : Finset α}
    (hR : R ⊆ σ.erase a) :
    ∀ t, B σ a z J t ≠ 0 → Disjoint R t := by
  intro t ht
  unfold B at ht
  rw [Finsupp.add_apply] at ht
  have hRσ : R ⊆ σ := hR.trans (erase_subset _ _)
  by_cases hcut : cut σ (σ \ insert a J) z t ≠ 0
  · exact Disjoint.mono_left hRσ (cut_support hcut).1.symm
  · have h' : adjoin {a} (cut σ (σ \ J) z) t ≠ 0 := fun h => ht (by simp_all)
    obtain ⟨u,hu,rfl⟩ := adjoin_support h'
    apply Finset.disjoint_union_right.mpr
    exact ⟨Finset.disjoint_singleton_right.mpr (fun ha => notMem_erase _ _ (hR ha)),
      Disjoint.mono_left hRσ (cut_support hu).1.symm⟩

theorem B_adjoin_support {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {σ : Finset α} {a : α} (ha : a ∈ σ) {z : Ch α} (hz : supp F S σ.card z)
    {J R : Finset α} (hJ : J ⊆ σ.erase a) (hR : R ⊆ σ.erase a)
    (hRJ : Disjoint R J) {u : Finset α}
    (hu : adjoin R (B σ a z J) u ≠ 0) :
    u ∈ S ∧ u.card = R.card + J.card + 1 ∧ u ∩ σ ⊆ insert a R := by
  have hJσ : J ⊆ σ := hJ.trans (erase_subset _ _)
  have hna : a ∉ J := fun h => notMem_erase _ _ (hJ h)
  have hnR : a ∉ R := fun h => notMem_erase _ _ (hR h)
  have hR1 : R ⊆ σ \ insert a J := by
    intro v hv
    obtain ⟨hne,hmem⟩ := mem_erase.mp (hR hv)
    exact mem_sdiff.mpr ⟨hmem,fun hv' => (mem_insert.mp hv').elim hne (disjoint_left.mp hRJ hv)⟩
  have hR2 : R ∪ {a} ⊆ σ \ J := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact mem_sdiff.mpr ⟨(mem_erase.mp (hR hv)).2, disjoint_left.mp hRJ hv⟩
    · rw [mem_singleton] at hv
      subst v
      exact mem_sdiff.mpr ⟨ha,hna⟩
  unfold B at hu
  rw [map_add,adjoin_comp,Finsupp.add_apply] at hu
  by_cases h1 : adjoin R (cut σ (σ \ insert a J) z) u ≠ 0
  · obtain ⟨h1,h2,h3⟩ := cut_adjoin_support hS hz (insert_subset_iff.mpr ⟨ha,hJσ⟩) hR1 h1
    rw [card_insert_of_notMem hna] at h2
    exact ⟨h1,by omega,h3.trans (subset_insert _ _)⟩
  · have h2 : adjoin (R ∪ {a}) (cut σ (σ \ J) z) u ≠ 0 := fun h => hu (by simp_all)
    obtain ⟨h1,h2,h3⟩ := cut_adjoin_support hS hz hJσ hR2 h2
    have hun : R ∪ {a} = insert a R := by ext; simp
    rw [hun,card_insert_of_notMem hnR] at h2
    exact ⟨h1,by omega,by simpa [hun] using h3⟩

/-- Map the signed-grid face (R,J) to the chain e_R B_J, increasing degree by one. -/
def carrierMap (σ : Finset α) (a : α) (z : Ch α) :
    Ch (α ⊕ₗ α) →ₗ[F] Ch α :=
  Finsupp.linearCombination F (fun u => adjoin (pl u) (B σ a z (mi u)))

@[simp] theorem carrierMap_e (σ : Finset α) (a : α) (z : Ch α)
    (R J : Finset α) :
    carrierMap σ a z (e (jf R J)) = adjoin R (B σ a z J) := by
  simp [carrierMap,e,Finsupp.linearCombination_single]

theorem carrierMap_bd_face {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0)
    {u : Finset (α ⊕ₗ α)} (hR : pl u ⊆ σ.erase a) (hJ : mi u ⊆ σ.erase a) :
    bd F (carrierMap σ a z (e u)) = carrierMap σ a z (bd F (e u)) := by
  rw [← jf_pl_mi u,carrierMap_e,bd_e_jf,map_add,map_sum,map_sum]
  simp_rw [carrierMap_e]
  rw [bd_adjoin (B_disjoint (z := z) (J := mi u) hR),bd_B ha hJ hz,map_sum]

theorem carrierMap_bd {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0)
    {c : Ch (α ⊕ₗ α)}
    (hc : ∀ u, c u ≠ 0 → pl u ⊆ σ.erase a ∧ mi u ⊆ σ.erase a) :
    bd F (carrierMap σ a z c) = carrierMap σ a z (bd F c) := by
  have he : c = ∑ u ∈ c.support, c u • e u := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum,e,smul_single]
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  simp only [map_sum,map_smul]
  apply sum_congr rfl
  intro u hu
  rw [carrierMap_bd_face ha hz (hc u (mem_support_iff.mp hu)).1 (hc u (mem_support_iff.mp hu)).2]

theorem carrierMap_support {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {σ : Finset α} {a : α} (ha : a ∈ σ) {z : Ch α} (hz : supp F S σ.card z)
    {T : Finset α} (hT : T ⊆ σ.erase a)
    {n : ℕ} {c : Ch (α ⊕ₗ α)}
    (hc : supp F (carrier (σ.erase a) T) n c)
    {u : Finset α} (hu : carrierMap σ a z c u ≠ 0) :
    u ∈ S ∧ u.card = n+1 ∧ u ∩ σ ⊆ insert a T := by
  have he : c = ∑ v ∈ c.support, c v • e v := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp [Finsupp.sum,e,smul_single]
  rw [he,map_sum,Finset.sum_apply'] at hu
  obtain ⟨v,hv,hv'⟩ := exists_ne_zero_of_sum_ne_zero hu
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul] at hv'
  have hne := right_ne_zero_of_mul hv'
  obtain ⟨hvS,hvcard⟩ := (supp_iff F).mp hc _ (mem_support_iff.mp hv)
  change pl v ⊆ T ∧ mi v ⊆ σ.erase a ∧ Disjoint (pl v) (mi v) at hvS
  rw [← jf_pl_mi v,carrierMap_e] at hne
  obtain ⟨h1,h2,h3⟩ := B_adjoin_support hS ha hz hvS.2.1 (hvS.1.trans hT) hvS.2.2 hne
  exact ⟨h1,by rw [← hvcard,card_eq]; exact h2,h3.trans (insert_subset_insert _ hvS.1)⟩

/-- Images of faces containing w but not a. -/
def fSimple (σ : Finset α) (a : α) (z : Ch α) (T : Finset α) : Ch α :=
  adjoin T (cut σ (σ.erase a) z)

theorem fSimple_support {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {σ : Finset α} {a : α} (ha : a ∈ σ) {z : Ch α} (hz : supp F S σ.card z)
    {T : Finset α} (hT : T ⊆ σ.erase a) {u : Finset α}
    (hu : fSimple σ a z T u ≠ 0) :
    u ∈ S ∧ u.card = T.card+1 ∧ u ∩ σ ⊆ T := by
  have hs : σ \ ({a} : Finset α) = σ.erase a := by ext; simp [and_comm]
  have hu' : adjoin T (cut σ (σ \ ({a} : Finset α)) z) u ≠ 0 := by simpa [hs,fSimple] using hu
  obtain ⟨h1,h2,h3⟩ := cut_adjoin_support hS hz (singleton_subset_iff.mpr ha)
      (by simpa [hs] using hT) hu'
  simpa using ⟨h1,h2,h3⟩

theorem fSimple_bd {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0) (htop : cut σ σ z = e ∅)
    {T : Finset α} (hT : T ⊆ σ.erase a) :
    bd F (fSimple σ a z T) = e T + ∑ v ∈ T, fSimple σ a z (T.erase v) := by
  rw [fSimple,bd_adjoin (cut_support_disjoint (hR := hT.trans (erase_subset _ _))),
    bd_cut_erase ha hz htop,adjoin_e,union_empty,add_comm]
  rfl

/-- Images of faces containing both w and a, for T a proper subset of σ.erase a. -/
def fMixed (σ : Finset α) (a : α) (z : Ch α) (T : Finset α) : Ch α :=
  carrierMap σ a z (carrierChain (σ.erase a) T)

theorem fMixed_support {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {σ : Finset α} {a : α} (ha : a ∈ σ) {z : Ch α} (hz : supp F S σ.card z)
    {T : Finset α} (hT : T ⊂ σ.erase a) {u : Finset α}
    (hu : fMixed σ a z T u ≠ 0) :
    u ∈ S ∧ u.card = T.card+2 ∧ u ∩ σ ⊆ insert a T := by
  exact carrierMap_support hS ha hz hT.le (carrierChain_spec hT).1 hu

theorem fMixed_bd {σ : Finset α} {a : α} {z : Ch α}
    (ha : a ∈ σ) (hz : bd F z = 0) (htop : cut σ σ z = e ∅)
    {T : Finset α} (hT : T ⊂ σ.erase a) :
    bd F (fMixed σ a z T) = fSimple σ a z T + e (insert a T) +
      ∑ v ∈ T, fMixed σ a z (T.erase v) := by
  unfold fMixed
  have hspec := carrierChain_spec hT
  have hmem : ∀ u, carrierChain (σ.erase a) T u ≠ 0 →
      pl u ⊆ σ.erase a ∧ mi u ⊆ σ.erase a := by
    intro u hu
    have hs := ((supp_iff F).mp hspec.1 _ hu).1
    change pl u ⊆ T ∧ mi u ⊆ σ.erase a ∧ Disjoint (pl u) (mi u) at hs
    exact ⟨hs.1.trans hT.le,hs.2.1⟩
  rw [carrierMap_bd ha hz hmem,hspec.2,map_add,map_sum,carrierMap_e,B_empty htop,
    map_add,adjoin_e]
  have heq : T ∪ {a} = insert a T := by ext; simp
  rw [heq]
  rfl

end TopComb.BoundaryMinor
