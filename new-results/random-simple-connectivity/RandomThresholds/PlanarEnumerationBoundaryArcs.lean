import RandomThresholds.PlanarEnumerationRootSplit
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

/-- A two-color partition of the boundary edges punctured at a root edge:
the color is constant on either side of the unique possible switch. -/
theorem arc_color_partition (n k : ℕ) (hk : 1 < k) (hkn : k < n)
    (P Q : ℕ → Prop) (hcover : ∀ i, 0 < i → i < n → P i ∨ Q i)
    (hdis : ∀ i, ¬ (P i ∧ Q i))
    (hfirst : P 1) (hlast : Q (n-1))
    (hstep : ∀ i, 0 < i → i+1 < n → i+1 ≠ k →
      ¬ (P i ∧ Q (i+1)) ∧ ¬ (Q i ∧ P (i+1))) :
    (∀ i, 0 < i → i < k → P i) ∧ (∀ i, k ≤ i → i < n → Q i) := by
  have hP : ∀ i, 0 < i → i < k → P i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hik
      by_cases h : i=0
      · simpa [h] using hfirst
      · have hp := ih (by omega) (by omega)
        rcases hcover (i+1) (by omega) (by omega) with hp' | hq'
        · exact hp'
        · exact False.elim ((hstep i (by omega) (by omega) (by omega)).1 ⟨hp,hq'⟩)
  refine ⟨hP,?_⟩
  intro i hik hin
  have htail : ∀ j, i ≤ j → j < n → P i → P j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hij hjn hpi
      by_cases h : i=j+1
      · simpa [h] using hpi
      · have hp := ih (by omega) (by omega) hpi
        rcases hcover (j+1) (by omega) (by omega) with hp' | hq'
        · exact hp'
        · exact False.elim ((hstep j (by omega) (by omega) (by omega)).1 ⟨hp,hq'⟩)
  rcases hcover i (by omega) hin with hp | hq
  · exact False.elim (hdis (n-1) ⟨htail (n-1) (by omega) (by omega) hp,hlast⟩)
  · exact hq

omit [Finite V] in theorem cycle_edge_injective {m : ℕ} {c : Fin (m+3) → V}
    (hc : Function.Injective c) :
    Function.Injective (fun i : Fin (m+3) => ({c i,c (i+1)} : Finset V)) := by
  intro i j he
  change ({c i,c (i+1)} : Finset V) = {c j,c (j+1)} at he
  have hm : c i ∈ ({c j,c (j+1)} : Finset V) := he ▸ (by simp)
  have hn : c (i+1) ∈ ({c j,c (j+1)} : Finset V) := he ▸ (by simp)
  simp only [mem_insert,mem_singleton,hc.eq_iff] at hm hn
  rcases hm with h | h
  · exact h
  · rcases hn with h' | h'
    · have hh : j-1=i := by rw [← h',add_sub_cancel_right]
      exact False.elim (fin_sub_one_ne_add_one j (hh.trans h))
    · exact False.elim (fin_ne_add_one i (h.trans h'.symm))

def cycleIndex (m i : ℕ) : Fin (m+3) := ⟨i%(m+3),Nat.mod_lt _ (by omega)⟩

theorem cycleIndex_val_lt {m i : ℕ} (hi : i < m+3) : (cycleIndex m i).val=i :=
  Nat.mod_eq_of_lt hi

theorem cycleIndex_succ (m i : ℕ) (hi : i < m+3) :
    cycleIndex m (i+1) = cycleIndex m i+1 := by
  apply Fin.ext
  rw [Fin.val_add_one,cycleIndex_val_lt hi]
  split_ifs with h
  · have he := congrArg Fin.val h
    rw [cycleIndex_val_lt hi,Fin.val_last] at he
    have hh : i+1=m+3 := by omega
    simp [cycleIndex,hh]
  · have hh : i+1 < m+3 := by
      by_contra! hh
      apply h
      apply Fin.ext
      rw [cycleIndex_val_lt hi,Fin.val_last]
      omega
    exact cycleIndex_val_lt hh

theorem cycleIndex_zero (m : ℕ) : cycleIndex m 0 = 0 := by apply Fin.ext; simp [cycleIndex]
theorem cycleIndex_one (m : ℕ) : cycleIndex m 1 = 1 := by
  apply Fin.ext
  rw [cycleIndex_val_lt (by omega)]
  simp

theorem cycleIndex_wrap (m : ℕ) : cycleIndex m (m+3) = 0 := by
  apply Fin.ext; simp [cycleIndex]

def diskEdge {m : ℕ} (c : Fin (m+3) → V) (i : ℕ) : Finset V :=
  {c (cycleIndex m i),c (cycleIndex m (i+1))}

omit [Finite V] in theorem diskEdge_card {m i : ℕ} {c : Fin (m+3) → V}
    (hc : Function.Injective c) (hi : i < m+3) : (diskEdge c i).card=2 := by
  unfold diskEdge
  rw [cycleIndex_succ m i hi]
  exact card_pair (fun h => fin_ne_add_one _ (hc h))

omit [Finite V] in theorem root_split_arcs {m : ℕ} (D : OrderedDisk V m) (k : ℕ)
    (hk : 1 < k) (hkn : k < m+3)
    {A B : PC V}
    (_hA : A.IsCombinatorialBall 2) (_hB : B.IsCombinatorialBall 2)
    (hun : A ⊔ B ⊔ simplex {D.order 0,D.order 1,D.order (cycleIndex m k)} = D.disk)
    (hAB : A ⊓ B = simplex {D.order (cycleIndex m k)})
    (_hAF : A ⊓ simplex {D.order 0,D.order 1,D.order (cycleIndex m k)} =
      simplex {D.order 0,D.order (cycleIndex m k)})
    (_hBF : B ⊓ simplex {D.order 0,D.order 1,D.order (cycleIndex m k)} =
      simplex {D.order 1,D.order (cycleIndex m k)})
    (hAc : A.IsBoundaryRidge 2 {D.order 0,D.order (cycleIndex m k)})
    (hBc : B.IsBoundaryRidge 2 {D.order 1,D.order (cycleIndex m k)})
    (hDac : ¬ D.disk.IsBoundaryRidge 2 {D.order 0,D.order (cycleIndex m k)})
    (hDbc : ¬ D.disk.IsBoundaryRidge 2 {D.order 1,D.order (cycleIndex m k)}) :
    (∀ i, 0 < i → i < k → diskEdge D.order i ∈ B) ∧
    (∀ i, k ≤ i → i < m+3 → diskEdge D.order i ∈ A) := by
  let c := D.order
  let x := c 0
  let y := c 1
  let z := c (cycleIndex m k)
  let F := simplex ({x,y,z} : Finset V)
  have hxy : x ≠ y := fun h => fin_ne_add_one (0 : Fin (m+3)) (D.injective h)
  have hxz : x ≠ z := by
    intro he
    have hc := congrArg Fin.val (D.injective he)
    rw [cycleIndex_val_lt hkn] at hc
    simp at hc
    omega
  have hyz : y ≠ z := by
    intro he
    have hc := congrArg Fin.val (D.injective he)
    rw [cycleIndex_val_lt hkn] at hc
    simp at hc
    omega
  have hxc : ({x} : Finset V) ∈ A :=
    (A.isRelLowerSet_faces (isRidge_iff.mp hAc.1).1).2 (by simp [x,c]) (by simp)
  have hyc : ({y} : Finset V) ∈ B :=
    (B.isRelLowerSet_faces (isRidge_iff.mp hBc.1).1).2 (by simp [y,c]) (by simp)
  have hxn : ({x} : Finset V) ∉ B := by
    intro hm
    have hh : ({x} : Finset V) ∈ A⊓B := mem_inf.mpr ⟨hxc,hm⟩
    rw [hAB,mem_simplex] at hh
    exact hxz (mem_singleton.mp (singleton_subset_iff.mp hh.2))
  have hyn : ({y} : Finset V) ∉ A := by
    intro hm
    have hh : ({y} : Finset V) ∈ A⊓B := mem_inf.mpr ⟨hm,hyc⟩
    rw [hAB,mem_simplex] at hh
    exact hyz (mem_singleton.mp (singleton_subset_iff.mp hh.2))
  have hboundary : ∀ i, i < m+3 → D.disk.IsBoundaryRidge 2 (diskEdge c i) := by
    intro i hi
    unfold diskEdge
    rw [cycleIndex_succ m i hi]
    exact orderedDisk_boundary_edge D _
  have hcover : ∀ i, 0 < i → i < m+3 → diskEdge c i ∈ B ∨ diskEdge c i ∈ A := by
    intro i hi hin
    have hmem : diskEdge c i ∈ D.disk := (isRidge_iff.mp (hboundary i hin).1).1
    rw [← hun,PreAbstractSimplicialComplex.mem_sup,PreAbstractSimplicialComplex.mem_sup] at hmem
    rcases hmem with (hm | hm) | hF
    · exact Or.inr hm
    · exact Or.inl hm
    · have hs := (mem_simplex.mp hF).2
      have hc := diskEdge_card D.injective hin
      have he : diskEdge c i = {x,y} ∨ diskEdge c i = {x,z} ∨ diskEdge c i = {y,z} := by
        obtain ⟨u,v,huv,huv'⟩ := card_eq_two.mp hc
        have hu := hs (show u∈diskEdge c i by rw [huv']; simp)
        have hv := hs (show v∈diskEdge c i by rw [huv']; simp)
        change u ∈ ({x,y,z} : Finset V) at hu
        change v ∈ ({x,y,z} : Finset V) at hv
        simp only [mem_insert,mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact False.elim (huv rfl) | exact Or.inl huv' | exact Or.inl (huv'.trans (pair_comm _ _)) | exact Or.inr (Or.inl huv') | exact Or.inr (Or.inl (huv'.trans (pair_comm _ _))) | exact Or.inr (Or.inr huv') | exact Or.inr (Or.inr (huv'.trans (pair_comm _ _)))
      rcases he with he | he | he
      · have h0 : diskEdge c 0 = {x,y} := by simp [diskEdge,cycleIndex_zero,cycleIndex_one,x,y]
        have hi0 := cycle_edge_injective D.injective (show ({c (cycleIndex m i), c (cycleIndex m i+1)} : Finset V) =
            {c (cycleIndex m 0),c (cycleIndex m 0+1)} by
              rw [← cycleIndex_succ m i hin,← cycleIndex_succ m 0 (by omega)]
              exact he.trans h0.symm)
        have hh := congrArg Fin.val hi0
        rw [cycleIndex_val_lt hin,cycleIndex_val_lt (by omega : 0 < m+3)] at hh
        omega
      · exact False.elim (hDac (he ▸ hboundary i hin))
      · exact False.elim (hDbc (he ▸ hboundary i hin))
  have hdis : ∀ i, ¬ (diskEdge c i ∈ B ∧ diskEdge c i ∈ A) := by
    intro i hh
    have hm : diskEdge c i ∈ A⊓B := mem_inf.mpr ⟨hh.2,hh.1⟩
    rw [hAB,mem_simplex] at hm
    have hs := hm.2
    have h1 := hs (show c (cycleIndex m i) ∈ diskEdge c i by simp [diskEdge])
    have h2 := hs (show c (cycleIndex m (i+1)) ∈ diskEdge c i by simp [diskEdge])
    have he : cycleIndex m i = cycleIndex m (i+1) :=
      D.injective ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
    have hi := congrArg Fin.val he
    simp only [cycleIndex] at hi
    have hn : 1 < m+3 := by omega
    have hmod := Nat.add_mod i 1 (m+3)
    rw [Nat.mod_eq_of_lt hn] at hmod
    rw [hmod] at hi
    have hlt := Nat.mod_lt i (show 0 < m+3 by omega)
    by_cases hh : i%(m+3)+1 < m+3
    · rw [Nat.mod_eq_of_lt hh] at hi
      omega
    · have hh' : i%(m+3)+1=m+3 := by omega
      rw [hh',Nat.mod_self] at hi
      omega
  have hfirst : diskEdge c 1 ∈ B := by
    rcases hcover 1 (by omega) (by omega) with h | h
    · exact h
    · exact False.elim (hyn ((A.isRelLowerSet_faces h).2
        (singleton_subset_iff.mpr (by simp [diskEdge,cycleIndex_one,y])) (by simp)))
  have hlast : diskEdge c (m+3-1) ∈ A := by
    rcases hcover (m+3-1) (by omega) (by omega) with h | h
    · apply False.elim
      apply hxn
      apply (B.isRelLowerSet_faces h).2 _ (by simp)
      rw [singleton_subset_iff]
      have he : m+3-1+1=m+3 := by omega
      simp [diskEdge,cycleIndex_wrap,x]
    · exact h
  have hstep : ∀ i, 0 < i → i+1 < m+3 → i+1 ≠ k →
      ¬ (diskEdge c i ∈ B ∧ diskEdge c (i+1) ∈ A) ∧
      ¬ (diskEdge c i ∈ A ∧ diskEdge c (i+1) ∈ B) := by
    intro i hi hin hnk
    have hne : c (cycleIndex m (i+1)) ≠ z := by
      intro he
      have hh := congrArg Fin.val (D.injective he)
      rw [cycleIndex_val_lt hin,cycleIndex_val_lt hkn] at hh
      exact hnk hh
    have h1 : ({c (cycleIndex m (i+1))} : Finset V) ⊆ diskEdge c i := by simp [diskEdge]
    have h2 : ({c (cycleIndex m (i+1))} : Finset V) ⊆ diskEdge c (i+1) := by simp [diskEdge]
    constructor
    · rintro ⟨hb,ha⟩
      have hm : ({c (cycleIndex m (i+1))} : Finset V) ∈ A⊓B :=
        mem_inf.mpr ⟨(A.isRelLowerSet_faces ha).2 h2 (by simp),(B.isRelLowerSet_faces hb).2 h1 (by simp)⟩
      rw [hAB,mem_simplex] at hm
      exact hne (mem_singleton.mp (singleton_subset_iff.mp hm.2))
    · rintro ⟨ha,hb⟩
      have hm : ({c (cycleIndex m (i+1))} : Finset V) ∈ A⊓B :=
        mem_inf.mpr ⟨(A.isRelLowerSet_faces ha).2 h1 (by simp),(B.isRelLowerSet_faces hb).2 h2 (by simp)⟩
      rw [hAB,mem_simplex] at hm
      exact hne (mem_singleton.mp (singleton_subset_iff.mp hm.2))
  exact arc_color_partition (m+3) k hk hkn _ _ hcover hdis hfirst hlast hstep

#print axioms root_split_arcs
end RandomThresholds.PlanarEnumeration
