module

public import TopComb.Probability.RandomGraph.ActualFlagTopHomology
public import TopComb.Simplicial.Homology.Join
public import Mathlib.Data.List.FinRange

/-!
# Top cycles of disjoint cross-polytope boundary families

A boundary's oriented fundamental cycle is constructed by iterating
differences of the two cone operators on each opposite pair. The
coefficient at every facet is a unit. The zero-boundary equations on
ridges determine all top coefficients from one coefficient per
boundary, giving a basis of the top integral homology.
-/

@[expose] public section
noncomputable section

open Set Finset Finsupp Function TopComb.SetChain
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [LinearOrder V]

/-- The part of a transversal on a specified list of axes. -/
def partialCrossFacet {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d+1) → Bool)
    (l : List (Fin (d+1))) : Finset V :=
  l.toFinset.image (fun i => f (i,c i))

@[simp] theorem partialCrossFacet_nil {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) : partialCrossFacet f c [] = ∅ := by simp [partialCrossFacet]

@[simp] theorem partialCrossFacet_cons {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (i : Fin (d+1)) (l : List (Fin (d+1))) :
    partialCrossFacet f c (i :: l) = insert (f (i,c i)) (partialCrossFacet f c l) := by
  simp [partialCrossFacet]

theorem notMem_partialCrossFacet_axis {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) {i : Fin (d+1)} (b : Bool)
    {l : List (Fin (d+1))} (hi : i ∉ l) :
    f (i,b) ∉ partialCrossFacet f c l := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hji : j = i := congrArg Prod.fst (f.injective he)
  exact hi (List.mem_toFinset.mp (hji ▸ hj))

theorem partialCrossFacet_update_of_notMem {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) {i : Fin (d+1)} (b : Bool)
    {l : List (Fin (d+1))} (hi : i ∉ l) :
    partialCrossFacet f (Function.update c i b) l = partialCrossFacet f c l := by
  apply Finset.image_congr
  intro j hj
  have hji : j ≠ i := fun he => hi (List.mem_toFinset.mp (he ▸ hj))
  simp [Function.update_of_ne hji]

/-- Oriented cross-polytope fundamental cycle on a list of opposite pairs. -/
def crossCycleList {d : ℕ} (f : CrossVertex d ↪ V) :
    List (Fin (d+1)) → (Finset V →₀ ℤ)
  | [] => single ∅ 1
  | i :: l => cone ℤ (f (i,false)) (crossCycleList f l) -
      cone ℤ (f (i,true)) (crossCycleList f l)

theorem bd_crossCycleList {d : ℕ} (f : CrossVertex d ↪ V) (l : List (Fin (d+1))) :
    bd ℤ (crossCycleList f l) = 0 := by
  induction l with
  | nil => simp [crossCycleList,bd_single_one,bdFace]
  | cons i l ih =>
    simp [crossCycleList,map_sub,bd_cone_eq,ih]

/-- Every nonzero coefficient has one vertex from each specified axis. -/
theorem crossCycleList_support {d : ℕ} (f : CrossVertex d ↪ V)
    {l : List (Fin (d+1))} (hl : l.Nodup) {s : Finset V}
    (hs : crossCycleList f l s ≠ 0) :
    ∃ c, s = partialCrossFacet f c l := by
  induction l generalizing s with
  | nil =>
    refine ⟨fun _ => false,?_⟩
    by_contra he
    simp at he
    exact hs (by simp [crossCycleList,Ne.symm he])
  | cons i l ih =>
    have hne : i ∉ l := (List.nodup_cons.mp hl).1
    have hn : cone ℤ (f (i,false)) (crossCycleList f l) s ≠ 0 ∨
        cone ℤ (f (i,true)) (crossCycleList f l) s ≠ 0 := by
      by_contra! h
      exact hs (by simp [crossCycleList,h.1,h.2])
    rcases hn with hn | hn
    · obtain ⟨t,ht,_,rfl⟩ := exists_of_cone_apply_ne_zero ℤ hn
      obtain ⟨c,rfl⟩ := ih (List.nodup_cons.mp hl).2 ht
      exact ⟨Function.update c i false,by simp [partialCrossFacet_update_of_notMem _ _ _ hne]⟩
    · obtain ⟨t,ht,_,rfl⟩ := exists_of_cone_apply_ne_zero ℤ hn
      obtain ⟨c,rfl⟩ := ih (List.nodup_cons.mp hl).2 ht
      exact ⟨Function.update c i true,by simp [partialCrossFacet_update_of_notMem _ _ _ hne]⟩

/-- The coefficient at every selected transversal is ±1. -/
theorem crossCycleList_coeff_unit {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) {l : List (Fin (d+1))} (hl : l.Nodup) :
    crossCycleList f l (partialCrossFacet f c l) = 1 ∨
    crossCycleList f l (partialCrossFacet f c l) = -1 := by
  induction l with
  | nil => simp [crossCycleList]
  | cons i l ih =>
    have hne := (List.nodup_cons.mp hl).1
    specialize ih (List.nodup_cons.mp hl).2
    have hv (b : Bool) := notMem_partialCrossFacet_axis f c b hne
    have hwrong (b : Bool) (hb : b ≠ c i) :
        cone ℤ (f (i,b)) (crossCycleList f l) (partialCrossFacet f c (i :: l)) = 0 := by
      by_contra hn
      obtain ⟨t,ht,_,he⟩ := exists_of_cone_apply_ne_zero ℤ hn
      have hm : f (i,b) ∈ partialCrossFacet f c (i :: l) :=
        he.symm ▸ Finset.mem_insert_self _ _
      rw [partialCrossFacet_cons,Finset.mem_insert] at hm
      rcases hm with he | hm
      · exact hb (congrArg Prod.snd (f.injective he))
      · exact hv b hm
    cases hci : c i with
    | false =>
      have he := hwrong true (by simp [hci])
      rw [crossCycleList,Finsupp.sub_apply,he,sub_zero,partialCrossFacet_cons,hci,
        cone_apply_insert ℤ (hv false)]
      rcases ih with h | h <;> rcases neg_one_pow_eq_or ℤ (pos
        (insert (f (i,false)) (partialCrossFacet f c l)) (f (i,false))) with h' | h' <;>
        simp [sgn,h,h']
    | true =>
      have he := hwrong false (by simp [hci])
      rw [crossCycleList,Finsupp.sub_apply,he,zero_sub,partialCrossFacet_cons,hci,
        cone_apply_insert ℤ (hv true)]
      rcases ih with h | h <;> rcases neg_one_pow_eq_or ℤ (pos
        (insert (f (i,true)) (partialCrossFacet f c l)) (f (i,true))) with h' | h' <;>
        simp [sgn,h,h']

/-- The fundamental cycle on all signed axes. -/
def actualCrossCycle {d : ℕ} (f : CrossVertex d ↪ V) : Finset V →₀ ℤ :=
  crossCycleList f (List.finRange (d+1))

theorem partialCrossFacet_finRange {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) :
    partialCrossFacet f c (List.finRange (d+1)) = crosspolytopeFacet f c := by
  unfold partialCrossFacet crosspolytopeFacet
  congr 1
  ext i
  simp

theorem bd_actualCrossCycle {d : ℕ} (f : CrossVertex d ↪ V) :
    bd ℤ (actualCrossCycle f) = 0 := bd_crossCycleList f _

theorem actualCrossCycle_support {d : ℕ} (f : CrossVertex d ↪ V) {s : Finset V}
    (hs : actualCrossCycle f s ≠ 0) : ∃ c, s = crosspolytopeFacet f c := by
  obtain ⟨c,hc⟩ := crossCycleList_support f (List.nodup_finRange _) hs
  exact ⟨c,hc.trans (partialCrossFacet_finRange f c)⟩

theorem actualCrossCycle_coeff_unit {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) :
    actualCrossCycle f (crosspolytopeFacet f c) = 1 ∨
      actualCrossCycle f (crosspolytopeFacet f c) = -1 := by
  rw [← partialCrossFacet_finRange f c]
  exact crossCycleList_coeff_unit f c (List.nodup_finRange _)

/-- A facet contains exactly the specified sign on every axis. -/
theorem crossFacet_axis_sign {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d+1) → Bool)
    {i : Fin (d+1)} {b : Bool} (h : f (i,b) ∈ crosspolytopeFacet f c) : b = c i := by
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
  have hh := f.injective he
  have hij : j = i := congrArg Prod.fst hh
  subst j
  exact (congrArg Prod.snd hh).symm

theorem crossFacet_subset_range {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d+1) → Bool) :
    (crosspolytopeFacet f c : Set V) ⊆ Set.range f := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(j,c j),rfl⟩

theorem crossFacet_update_eq_insert_erase {d : ℕ} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (i : Fin (d+1)) (b : Bool) :
    crosspolytopeFacet f (Function.update c i b) =
      insert (f (i,b)) ((crosspolytopeFacet f c).erase (f (i,c i))) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases hji : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hji]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun he => hji (congrArg Prod.fst (f.injective he)),mem_crosspolytopeFacet_axis f c j⟩)
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_image.mpr ⟨i,mem_univ _,by simp⟩
    · obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
      have hji : j ≠ i := fun he => hn (he ▸ rfl)
      exact Finset.mem_image.mpr ⟨j,mem_univ _,by rw [Function.update_of_ne hji]⟩

section TopRank

variable [Fintype V]

/-- The zero-boundary equation propagates a zero coefficient across
one ridge of a boundary, because no other boundary has that ridge. -/
theorem cycle_zero_flip {d : ℕ} (hd : 0 < d) {T : Set (Finset V)}
    (B : Set (CrossVertex d ↪ V))
    (hB : B.Pairwise (fun e f => Disjoint (Set.range e) (Set.range f)))
    (hfaces : ∀ s : Finset V, d < s.card →
      (s ∈ T ↔ ∃ f ∈ B, ∃ c, s = crosspolytopeFacet f c))
    (z : cycles ℤ T d) (f : CrossVertex d ↪ V) (hf : f ∈ B)
    (c : Fin (d+1) → Bool) (i : Fin (d+1)) (hz : z.val (crosspolytopeFacet f c) = 0) :
    z.val (crosspolytopeFacet f (Function.update c i (!c i))) = 0 := by
  let ρ := (crosspolytopeFacet f c).erase (f (i,c i))
  let v := f (i,!c i)
  have hρ : ρ.card = d := by
    dsimp [ρ]
    rw [Finset.card_erase_of_mem (mem_crosspolytopeFacet_axis f c i),crosspolytopeFacet_card]
    omega
  have hv : v ∉ ρ := by
    intro hv
    have hsign := crossFacet_axis_sign f c (Finset.mem_of_mem_erase hv)
    change (!c i) = c i at hsign
    cases hci : c i <;> simp [hci] at hsign
  have hρfacet : ρ ⊆ crosspolytopeFacet f c := Finset.erase_subset _ _
  have hρaxis (j : Fin (d+1)) (hj : j ≠ i) : f (j,c j) ∈ ρ :=
    Finset.mem_erase.mpr ⟨fun he => hj (congrArg Prod.fst (f.injective he)),
      mem_crosspolytopeFacet_axis f c j⟩
  have hz' : ∀ w ∈ Finset.univ \ ρ, w ≠ v → z.val (insert w ρ) = 0 := by
    intro w hw hne
    by_contra hn
    have hws := (Finset.mem_sdiff.mp hw).2
    have hs := (supp_iff ℤ).mp (mem_cycles.mp z.property).1 (insert w ρ) hn
    obtain ⟨g,hg,b,he⟩ := (hfaces _ (by have := hs.2; omega)).mp hs.1
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hρ.symm ▸ hd)
    have hxf := crossFacet_subset_range f c (hρfacet hx)
    have hxg : x ∈ Set.range g := crossFacet_subset_range g b
      (he ▸ Finset.mem_insert_of_mem hx)
    have hgf : g = f := by
      by_contra hgf
      exact Set.disjoint_left.mp (hB hg hf hgf) hxg hxf
    subst g
    have hwb : w ∈ crosspolytopeFacet f b := he ▸ Finset.mem_insert_self w ρ
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hwb
    have hji : j = i := by
      by_contra hji
      have hjc : f (j,c j) ∈ crosspolytopeFacet f b :=
        he ▸ Finset.mem_insert_of_mem (hρaxis j hji)
      have hsign := crossFacet_axis_sign f b hjc
      exact hws (by rw [← hj,← hsign]; exact hρaxis j hji)
    subst j
    have hbi : b i = c i := by
      by_contra hbi
      have hflip : b i = !c i := by
        cases hci : c i <;> cases hbb : b i <;> simp [hci,hbb] at hbi ⊢
      exact hne (by rw [← hj,hflip])
    apply hn
    rw [← hj,hbi,show insert (f (i,c i)) ρ = crosspolytopeFacet f c from
      Finset.insert_erase (mem_crosspolytopeFacet_axis f c i)]
    exact hz
  have hbd : bd ℤ z.val = 0 := (mem_cycles.mp z.property).2
  have hbdρ := congrArg (fun p : Finset V →₀ ℤ => p ρ) hbd
  rw [bd_apply] at hbdρ
  rw [Finset.sum_eq_single v (fun w hw hne => by rw [hz' w hw hne,mul_zero])
    (fun hv' => (hv' (Finset.mem_sdiff.mpr ⟨mem_univ _,hv⟩)).elim)] at hbdρ
  have hzero : sgn ℤ (insert v ρ) v * z.val (insert v ρ) = 0 := hbdρ
  have hunit : sgn ℤ (insert v ρ) v ≠ 0 := (isUnit_neg_one.pow _).ne_zero
  rw [crossFacet_update_eq_insert_erase]
  exact (mul_eq_zero.mp hzero).resolve_left hunit

/-- A top cycle vanishing on one facet of every boundary is zero. -/
theorem cycle_eq_zero_of_base_zero {d : ℕ} (hd : 0 < d) {T : Set (Finset V)}
    (B : Set (CrossVertex d ↪ V))
    (hB : B.Pairwise (fun e f => Disjoint (Set.range e) (Set.range f)))
    (hfaces : ∀ s : Finset V, d < s.card →
      (s ∈ T ↔ ∃ f ∈ B, ∃ c, s = crosspolytopeFacet f c))
    (z : cycles ℤ T d)
    (hzero : ∀ f ∈ B, z.val (crosspolytopeFacet f (fun _ => false)) = 0) :
    z = 0 := by
  have hall (f : CrossVertex d ↪ V) (hf : f ∈ B) (c : Fin (d+1) → Bool) :
      z.val (crosspolytopeFacet f c) = 0 := by
    let mix : Finset (Fin (d+1)) → Fin (d+1) → Bool :=
      fun S j => if j ∈ S then c j else false
    have hm (S : Finset (Fin (d+1))) : z.val (crosspolytopeFacet f (mix S)) = 0 := by
      induction S using Finset.induction_on with
      | empty => simpa [mix] using hzero f hf
      | insert i S hi ih =>
        by_cases hci : c i = false
        · have he : mix (insert i S) = mix S := by
            funext j
            by_cases hj : j = i
            · subst j; simp [mix,hi,hci]
            · simp [mix,hj]
          rwa [he]
        · have htrue : c i = true := Bool.eq_true_of_not_eq_false hci
          have he : mix (insert i S) = Function.update (mix S) i (!(mix S) i) := by
            funext j
            by_cases hj : j = i
            · subst j; simp [mix,hi,htrue]
            · simp [mix,hj]
          rw [he]
          exact cycle_zero_flip hd B hB hfaces z f hf (mix S) i ih
    simpa [mix] using hm Finset.univ
  apply Subtype.ext
  ext s
  by_contra hn
  have hs := (supp_iff ℤ).mp (mem_cycles.mp z.property).1 s (by simpa using hn)
  obtain ⟨f,hf,c,rfl⟩ := (hfaces s (by have := hs.2; omega)).mp hs.1
  exact hn (by simp [hall f hf c])

/-- Normalize the fundamental cycle to have coefficient 1 at its
all-false facet. -/
def normalizedCrossCycle {d : ℕ} (f : CrossVertex d ↪ V) : Finset V →₀ ℤ :=
  actualCrossCycle f (crosspolytopeFacet f (fun _ => false)) • actualCrossCycle f

omit [Fintype V] in
@[simp] theorem normalizedCrossCycle_base {d : ℕ} (f : CrossVertex d ↪ V) :
    normalizedCrossCycle f (crosspolytopeFacet f (fun _ => false)) = 1 := by
  rcases actualCrossCycle_coeff_unit f (fun _ => false) with h | h <;>
    simp [normalizedCrossCycle,h]

omit [Fintype V] in
theorem normalizedCrossCycle_support {d : ℕ} (f : CrossVertex d ↪ V) {s : Finset V}
    (hs : normalizedCrossCycle f s ≠ 0) : ∃ c, s = crosspolytopeFacet f c := by
  apply actualCrossCycle_support f
  intro h
  exact hs (by simp [normalizedCrossCycle,h])

omit [Fintype V] in
theorem normalizedCrossCycle_mem_cycles {d : ℕ} {T : Set (Finset V)}
    (f : CrossVertex d ↪ V) (h : ∀ c, crosspolytopeFacet f c ∈ T) :
    normalizedCrossCycle f ∈ cycles ℤ T d := by
  apply mem_cycles.mpr
  constructor
  · apply (supp_iff ℤ).mpr
    intro s hs
    obtain ⟨c,rfl⟩ := normalizedCrossCycle_support f hs
    exact ⟨h c,crosspolytopeFacet_card f c⟩
  · simp [normalizedCrossCycle,map_smul,bd_actualCrossCycle]

/-- Evaluation of top cycles at one chosen facet of every boundary. -/
def crossCycleEvaluation {d : ℕ} (T : Set (Finset V))
    (B : Set (CrossVertex d ↪ V)) : cycles ℤ T d →ₗ[ℤ] (B → ℤ) where
  toFun z f := z.val (crosspolytopeFacet f.val (fun _ => false))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype V] in
/-- A normalized boundary cycle has zero coefficient at any other
boundary's base facet. -/
theorem normalizedCrossCycle_other_base {d : ℕ} {f g : CrossVertex d ↪ V}
    (hdis : Disjoint (Set.range f) (Set.range g)) :
    normalizedCrossCycle f (crosspolytopeFacet g (fun _ => false)) = 0 := by
  by_contra hn
  obtain ⟨c,he⟩ := normalizedCrossCycle_support f hn
  have hmem : g (0,false) ∈ crosspolytopeFacet g (fun _ => false) :=
    mem_crosspolytopeFacet_axis g _ 0
  exact Set.disjoint_left.mp hdis
    (crossFacet_subset_range f c (he ▸ hmem)) ⟨(0,false),rfl⟩

/-- Exact integral top cycles: the basis consists of one oriented
fundamental cycle for each vertex-disjoint boundary. -/
def crossCycleLinearEquiv {d : ℕ} (hd : 0 < d) {T : Set (Finset V)}
    (B : Set (CrossVertex d ↪ V))
    (hB : B.Pairwise (fun e f => Disjoint (Set.range e) (Set.range f)))
    (hfaces : ∀ s : Finset V, d < s.card →
      (s ∈ T ↔ ∃ f ∈ B, ∃ c, s = crosspolytopeFacet f c)) :
    cycles ℤ T d ≃ₗ[ℤ] (B → ℤ) := by
  classical
  let := Fintype.ofFinite B
  let eval := crossCycleEvaluation T B
  have hinj : Function.Injective eval := by
    intro z w h
    apply sub_eq_zero.mp
    apply cycle_eq_zero_of_base_zero hd B hB hfaces
    intro f hf
    have he := congrFun h ⟨f,hf⟩
    exact sub_eq_zero.mpr he
  let generator (f : B) : cycles ℤ T d :=
    ⟨normalizedCrossCycle f.val,normalizedCrossCycle_mem_cycles f.val
      (fun c => (hfaces _ (by rw [crosspolytopeFacet_card]; omega)).mpr
        ⟨f.val,f.property,c,rfl⟩)⟩
  have heval (f g : B) : eval (generator f) g = if f = g then 1 else 0 := by
    by_cases he : f = g
    · subst g
      rw [ite_eq_left rfl]
      exact normalizedCrossCycle_base f.val
    · rw [ite_eq_right he]
      exact normalizedCrossCycle_other_base (hB f.property g.property
        (fun h => he (Subtype.ext h)))
  have hsurj : Function.Surjective eval := by
    intro a
    refine ⟨∑ f : B, a f • generator f,?_⟩
    funext g
    rw [map_sum]
    simp only [map_smul,Fintype.sum_apply,Pi.smul_apply,smul_eq_mul,heval]
    rw [Finset.sum_eq_single g (fun f _ hne => by simp [hne])
      (fun h => by simp at h)]
    simp
  exact LinearEquiv.ofBijective eval ⟨hinj,hsurj⟩

/-- If no faces have dimension above d and the d-faces are a disjoint
cross-polytope family, the actual reduced simplicial homology has one
integer coordinate per embedded boundary. -/
def crossTopRedHomLinearEquiv {d : ℕ} (hd : 0 < d) {T : Set (Finset V)}
    (B : Set (CrossVertex d ↪ V))
    (hB : B.Pairwise (fun e f => Disjoint (Set.range e) (Set.range f)))
    (hfaces : ∀ s : Finset V, d < s.card →
      (s ∈ T ↔ ∃ f ∈ B, ∃ c, s = crosspolytopeFacet f c)) :
    RedHom ℤ T d ≃ₗ[ℤ] (B → ℤ) := by
  have hdim : ∀ s ∈ T, s.card ≤ d+1 := by
    intro s hs
    by_contra! h
    obtain ⟨f,_,c,rfl⟩ := (hfaces s (by omega)).mp hs
    rw [crosspolytopeFacet_card] at h
    omega
  have hb := topBoundaries_eq_bot hdim
  have hinj : Function.Injective (homClass ℤ T d) := by
    intro z w h
    apply Subtype.ext
    have hh := homClass_eq_iff.mp h
    rw [hb,Submodule.mem_bot] at hh
    exact sub_eq_zero.mp hh
  let e := LinearEquiv.ofBijective (homClass ℤ T d) ⟨hinj,homClass_surjective d⟩
  exact e.symm.trans (crossCycleLinearEquiv hd B hB hfaces)

/-- Distinct original embedded copies, indexed by their actual edge sets. -/
def graphCrossEdgeSets (d : ℕ) (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ f : CrossVertex d ↪ V, CrossCopy G f ∧ crossEdges f = E}

/-- The terminal representatives are in bijection with all original
embedded cross-polytope boundaries: every terminal copy is original,
and every original maximal copy survived. -/
def terminalCrossCopiesEquiv {d : ℕ} (hd : 0 < d) (G : SimpleGraph V)
    {T : Set (Finset V)} (hT : T ⊆ allCliqueFaces G)
    (B : Set (CrossVertex d ↪ V))
    (hB : B.Pairwise (fun e f => Disjoint (Set.range e) (Set.range f)))
    (hfaces : ∀ s : Finset V, d < s.card →
      (s ∈ T ↔ ∃ f ∈ B, ∃ c, s = crosspolytopeFacet f c))
    (hsurvive : ∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c, crosspolytopeFacet f c ∈ T)
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g)) :
    B ≃ graphCrossEdgeSets d G := by
  have hcopy (f : B) : CrossCopy G f.val := crossCopy_of_all_facets f.val
    (fun c => hT ((hfaces _ (by rw [crosspolytopeFacet_card]; omega)).mpr
      ⟨f.val,f.property,c,rfl⟩))
  let e (f : B) : graphCrossEdgeSets d G := ⟨crossEdges f.val,f.val,hcopy f,rfl⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · intro f g h
    by_contra hne
    have he : crossEdges f.val = crossEdges g.val := congrArg Subtype.val h
    obtain ⟨b,hb⟩ := crossFacet_exists_eq_of_crossEdges_eq hd f.val g.val he (fun _ => false)
    have hm : f.val (0,false) ∈ crosspolytopeFacet f.val (fun _ => false) :=
      mem_crosspolytopeFacet_axis f.val _ 0
    exact Set.disjoint_left.mp (hB f.property g.property (fun h => hne (Subtype.ext h)))
      ⟨(0,false),rfl⟩ (crossFacet_subset_range g.val b (hb ▸ hm))
  · intro E
    obtain ⟨f,hf,hE⟩ := E.property
    obtain ⟨g,hg,b,hb⟩ := (hfaces (crosspolytopeFacet f (fun _ => false))
      (by rw [crosspolytopeFacet_card]; omega)).mp (hsurvive f hf _)
    have he : crossEdges g = crossEdges f := by
      by_contra hn
      have hdis := hclean g f (hcopy ⟨g,hg⟩) hf hn
      have hx : f (0,false) ∈ crosspolytopeFacet g b :=
        hb ▸ mem_crosspolytopeFacet_axis f (fun _ => false) 0
      have h₁ : f (0,false) ∈ crossSupport g := by
        change f (0,false) ∈ (crossSupport g : Set V)
        rw [coe_crossSupport]
        exact crossFacet_subset_range g b hx
      have h₂ : f (0,false) ∈ crossSupport f := by
        change f (0,false) ∈ (crossSupport f : Set V)
        rw [coe_crossSupport]
        exact ⟨(0,false),rfl⟩
      exact Finset.disjoint_left.mp hdis h₁ h₂
    exact ⟨⟨g,hg⟩,Subtype.ext (he.trans hE)⟩

/-- **Exact top singular homology.** If the original clique complex
almost collapses and the boundary copies are clean (pairwise disjoint
unless identical, with maximal facets), its integral singular homology
has precisely one integer coordinate per actual unlabelled edge copy. -/
theorem graph_singularHomology_equiv_crossEdgeSets {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) (h : AlmostHighCollapsible d (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g))
    (hmax : ∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c w,
      w ∉ crosspolytopeFacet f c → ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u) :
    Nonempty (((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization))) ≃ₗ[ℤ]
      (graphCrossEdgeSets d G → ℤ)) := by
  obtain ⟨T,hT,hcross⟩ := graph_almostVertexDisjointHighCollapsible_of_clean (by omega) G h hclean
  obtain ⟨B,hB,hfaces⟩ := hcross
  have hsurvive (f : CrossVertex d ↪ V) (hf : CrossCopy G f) :
      ∀ c, crosspolytopeFacet f c ∈ T :=
    hT.crossFacets_survive f (crossCopy_facet_isClique hf)
      (crossFacet_maximal_of_no_extension f (hmax f hf))
  let eB := terminalCrossCopiesEquiv (by omega) G hT.subset B hB hfaces hsurvive hclean
  let L := highCollapseTerminalAbstract hd hT
  have hCollapse : PreAbstractSimplicialComplex.CollapsesTo
      G.cliqueComplex.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex := by
    rw [← toNonemptyComplex_allCliqueFaces]
    exact hT.toNonemptyComplex (by omega) (allCliqueFaces_downward G)
  obtain ⟨eL⟩ := homotopyEquiv_of_abstract_collapses hCollapse
  let e₁ := LinearEquiv.ofBijective (ContinuousMap.singularHomologyMap ℤ d eL.toFun)
    (eL.bijective_singularHomologyMap ℤ d)
  have hfaces' (s : Finset V) (hs : d < s.card) :
      s ∈ cxFaces L ↔ ∃ f ∈ B, ∃ c, s = crosspolytopeFacet f c := by
    rw [← hfaces s hs]
    change s = ∅ ∨ s ∈ T ∧ s.Nonempty ↔ s ∈ T
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    simp [hn.ne_empty,hn]
  let e₂ := crossTopRedHomLinearEquiv (by omega) B hB hfaces'
  have he : Nonempty (RedHom ℤ (cxFaces L) d ≃ₗ[ℤ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of L.Realization))) := by
    let m := d-1
    have hm : d = m+1 := by dsimp [m]; omega
    rw [hm]
    exact ⟨redHomSingularLinearEquiv L ℤ m⟩
  obtain ⟨e₃⟩ := he
  exact ⟨((e₁.symm.trans e₃.symm).trans e₂).trans
    (LinearEquiv.piCongrLeft ℤ (fun _ : graphCrossEdgeSets d G => ℤ) eB)⟩

omit [LinearOrder V] in
/-- The edge-set index is exactly the finite unlabelled-copy counter
used in the random-graph moment theorem. -/
theorem graphCrossEdgeSets_eq_crossCopies (d : ℕ) (G : SimpleGraph V) :
    graphCrossEdgeSets d G = (crossCopies d G : Set (Finset (Sym2 V))) := by
  ext E
  simp [graphCrossEdgeSets,crossCopies]

/-- Exact rank of actual integral singular homology in the top degree,
as the number of original unlabelled embedded boundary copies. -/
theorem graph_singularHomology_finrank_eq_crossCount {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) (h : AlmostHighCollapsible d (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g))
    (hmax : ∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c w,
      w ∉ crosspolytopeFacet f c → ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u) :
    Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization)) = crossCount d G := by
  obtain ⟨e⟩ := graph_singularHomology_equiv_crossEdgeSets hd G h hclean hmax
  calc
    _ = Module.finrank ℤ (graphCrossEdgeSets d G → ℤ) := congrArg Cardinal.toNat e.rank_eq
    _ = crossCount d G := by
      rw [graphCrossEdgeSets_eq_crossCopies]
      rw [Module.finrank_pi]
      simp [crossCount]

/-- Whenever the random flag complex is almost d-collapsible with high
probability at the critical scale, its actual singular integral homology
is free of rank equal to the actual unlabelled boundary count with high
probability. -/
theorem whp_singularHomology_rank_of_whp_almostHighCollapsible {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 2 ≤ d)
    (h : WHP (criticalEdgeProb a d) (fun _ G => AlmostHighCollapsible d (allCliqueFaces G))) :
    WHP (criticalEdgeProb a d) (fun _ G =>
      Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization)) ∧
      Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization)) = crossCount d G) := by
  apply (h.and (whp_cross_copies_clean_critical ha (by omega))).mono
  intro n G hh
  exact ⟨graph_free_singularHomology_of_almostHighCollapsible hd G hh.1,
    graph_singularHomology_finrank_eq_crossCount hd G hh.1 hh.2.1 hh.2.2.2⟩

end TopRank

end TopComb.RandomGraph
