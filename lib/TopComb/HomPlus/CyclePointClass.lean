module

public import TopComb.HomPlus.PointClass

/-!
# The class of a vertex in the cohomology of `Hom(C_m, K_n)`

The cochain `σ_{0}^S(x)` for the support `S = V(C_m)` is a cocycle on the cells of `Hom₊(C_m, K_n)`
with full support; it represents the image of a generator of `H^{n-2}(Hom(K_2, K_n))` under the
restriction to an edge.

* `JoinComplex.cohomologous_zero_of_hom`: if this class is zero for `C_m` and there is a
  homomorphism `C_m → C_{m'}` that maps the edge `{0, 1}` to the edge `{0, 1}`, then the class is
  zero for `C_{m'}`.
* `JoinComplex.eq_zero_of_cohomologous_of_even`: for even `m` the class is zero only for `x = 0`,
  since the edge is a retract of the cycle.
* `JoinComplex.foldCycle`: the homomorphisms `C_m → C_5` for odd `m ≥ 5`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2, pp. 356–357.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

open ProductComplex HomComplex.HomSp

variable {m m' : ℕ} [NeZero m] [NeZero m'] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R}
  {ω : Fin n}

/-- The adjacency relation of `C_m` on a set of vertices. -/
abbrev cycleOn (S : Finset (Fin m)) : S → S → Prop := relOn (SimpleGraph.cycleGraph m).Adj S

/-- The set `{0, 1}` of vertices of `C_m`. -/
abbrev edgeSet (m : ℕ) [NeZero m] : Finset (Fin m) := {0, 1}

omit [NeZero m'] in
theorem val_one_of_two_le (hm : 2 ≤ m) : (1 : Fin m).val = 1 := by
  have := val_add_one' hm (0 : Fin m)
  rw [zero_add] at this
  rw [this, ite_eq_right (by simp; omega)]
  simp

theorem neighbour_mem_edgeSet :
    ∀ v ∈ ({0} : Finset (Fin m)), v - 1 ∈ edgeSet m ∨ v + 1 ∈ edgeSet m :=
  fun v hv => Or.inr (by
    rw [mem_singleton.1 hv, zero_add]
    exact mem_insert_of_mem (mem_singleton_self _))

/-- The cochains `σ_{0}^S(x)` for `S = {0, 1}` and for `S = V(C_m)`. -/
theorem cohomologous_cycle_iff (hm : 2 ≤ m) (hn : 2 ≤ n) {S : Finset (Fin m)} (hS : edgeSet m ⊆ S)
    (x : M) :
    (cochains (cycleOn S) (⊤ : SimpleGraph (Fin n)).Adj M).d (n - 2) (n - 2 + 1)
        (pointCochain (homCells (cycleOn S) (⊤ : SimpleGraph (Fin n)).Adj) M ω
          ⟨0, hS (mem_insert_self _ _)⟩ (n - 2) x) = 0 ∧
      (IsCob (cochains (cycleOn S) (⊤ : SimpleGraph (Fin n)).Adj M)
        (pointCochain (homCells (cycleOn S) (⊤ : SimpleGraph (Fin n)).Adj) M ω
          ⟨0, hS (mem_insert_self _ _)⟩ (n - 2) x) ↔
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω {0} x) 0) := by
  have h := cohomologous_arcCochain_iff (r := (SimpleGraph.cycleGraph m).Adj)
    (s := (⊤ : SimpleGraph (Fin n)).Adj) (ω := ω) (M := M) (by rwa [Fintype.card_fin])
    (hS (mem_insert_self _ _)) x (suppCob_arcCochain_cyclePlus hm (fun v hv =>
      (neighbour_mem_edgeSet v hv).imp (fun h => hS h) fun h => hS h) x)
  rwa [Fintype.card_fin] at h

/-- **Homomorphisms of cycles and the class of a vertex.** Let `f` be a homomorphism from `C_m` to
`C_{m'}` with `f 0 = 0` and `f 1 = 1`. If the class of `σ_{0}^S(x)`, `S = V(C_m)`, is zero, then so
is the corresponding class for `C_{m'}`. -/
theorem cohomologous_zero_of_hom (hm : 2 ≤ m) (hm' : 2 ≤ m') (hn : 2 ≤ n)
    (f : (SimpleGraph.cycleGraph m).Adj →r (SimpleGraph.cycleGraph m').Adj) (h0 : f 0 = 0)
    (h1 : f 1 = 1) (x : M)
    (h : Cohomologous (cyclePlus m (Fin n)) univ (arcCochain (cyclePlus m (Fin n)) univ ω {0} x) 0)
        :
    Cohomologous (cyclePlus m' (Fin n)) univ
      (arcCochain (cyclePlus m' (Fin n)) univ ω {0} x)
        0 := by
  let z := pointCochain (homCells (cycleOn (edgeSet m)) (⊤ : SimpleGraph (Fin n)).Adj) M ω
    ⟨0, mem_insert_self _ _⟩ (n - 2) x
  let F : cycleOn (univ : Finset (Fin m)) →r cycleOn (univ : Finset (Fin m')) :=
    ⟨fun v => ⟨f v, mem_univ _⟩, fun h => f.map_rel h⟩
  let g := relOnIncl (SimpleGraph.cycleGraph m).Adj (subset_univ (edgeSet m))
  have hg : Function.Injective g := relOnIncl_injective _
  have hg' : Function.Injective (F.comp g) := by
    have h01 : (0 : Fin m') ≠ 1 := (fin_one_ne_zero hm').symm
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : f a = f b := congrArg Subtype.val hab
    refine Subtype.ext ?_
    change a = b
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · rfl
    · rw [mem_singleton.1 hb, h0, h1] at hab'
      exact (h01 hab').elim
    · rw [mem_singleton.1 ha, h0, h1] at hab'
      exact (h01 hab'.symm).elim
    · rw [mem_singleton.1 ha, mem_singleton.1 hb]
  have hz := (cohomologous_cycle_iff (ω := ω) hm hn (subset_refl (edgeSet m)) x).1
  obtain ⟨a, ha⟩ := exists_comapCochain_pointCochain (M := M) (ω := ω) (q := n - 2)
    (v := (⟨0, mem_insert_self _ _⟩ : edgeSet m)) hg
    (comapCell_mem_homCells (s := (⊤ : SimpleGraph (Fin n)).Adj) g) x
  obtain ⟨b, hb⟩ := exists_comapCochain_pointCochain (M := M) (ω := ω) (q := n - 2)
    (v := (⟨0, mem_insert_self _ _⟩ : edgeSet m)) hg'
    (comapCell_mem_homCells (s := (⊤ : SimpleGraph (Fin n)).Adj) (F.comp g)) x
  have h₁ : IsCob _ ((comapCochains (⊤ : SimpleGraph (Fin n)).Adj M g hg).f (n - 2) z) := by
    have := (isCob_zsmul_iff a).2 ((cohomologous_cycle_iff (ω := ω) hm hn (subset_univ _) x).2.2 h)
    exact Eq.mpr (congrArg (IsCob _) ha) this
  have h₂ := isCob_comapCochains_of_comp g hg (F.comp g) hg' F rfl hz h₁
  have h₃ := (isCob_zsmul_iff b).1 (Eq.mp (congrArg (IsCob _) hb) h₂)
  refine (cohomologous_cycle_iff (ω := ω) hm' hn (subset_univ _) x).2.1 ?_
  have h₄ : (F.comp g) ⟨0, mem_insert_self _ _⟩ = (⟨0, mem_univ _⟩ : (univ : Finset (Fin m'))) :=
    Subtype.ext h0
  rwa [h₄] at h₃

/-- **Even cycles**: for even `m` the class of `σ_{0}^S(x)`, `S = V(C_m)`, is zero only for `x = 0`.
-/
theorem eq_zero_of_cohomologous_of_even (hm : 3 ≤ m) (hme : Even m) (hn : 3 ≤ n) (x : M)
    (h : Cohomologous (cyclePlus m (Fin n)) univ (arcCochain (cyclePlus m (Fin n)) univ ω {0} x) 0)
        :
    x = 0 := by
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  let z := pointCochain (homCells (cycleOn (edgeSet m)) (⊤ : SimpleGraph (Fin n)).Adj) M ω
    ⟨0, mem_insert_self _ _⟩ (n - 2) x
  have hadj : (SimpleGraph.cycleGraph m).Adj 0 1 := (cycleGraph_adj_iff hm2).2 (Or.inl (by simp))
  let c : Fin m → edgeSet m := fun v =>
    if v.val % 2 = 0 then ⟨0, mem_insert_self _ _⟩
    else ⟨1, mem_insert_of_mem (mem_singleton_self _)⟩
  have hc : ∀ v, cycleOn (edgeSet m) (c v) (c (v + 1)) := fun v => by
    have h₁ := val_add_one' hm2 v
    have h₂ := v.isLt
    obtain ⟨k, hk⟩ := hme
    by_cases h' : v.val % 2 = 0
    · have h₃ : (v + 1).val % 2 ≠ 0 := by
        rw [h₁]
        split_ifs <;> omega
      simp only [c, ite_eq_left h', ite_eq_right h₃]
      exact hadj
    · have h₃ : (v + 1).val % 2 = 0 := by
        rw [h₁]
        split_ifs <;> omega
      simp only [c, ite_eq_right h', ite_eq_left h₃]
      exact hadj.symm
  let F : cycleOn (univ : Finset (Fin m)) →r cycleOn (edgeSet m) :=
    ⟨fun v => c v, fun {a b} h' => by
      rcases (cycleGraph_adj_iff hm2).1 h' with h' | h'
      · rw [h']
        exact hc a
      · rw [h']
        exact (hc b).symm⟩
  let g := relOnIncl (SimpleGraph.cycleGraph m).Adj (subset_univ (edgeSet m))
  have hg : Function.Injective g := relOnIncl_injective _
  have hF : F.comp g = RelHom.id _ := RelHom.ext fun ⟨a, ha⟩ => by
    change c a = ⟨a, ha⟩
    rcases mem_insert.1 ha with rfl | ha
    · exact ite_eq_left (by simp)
    · obtain rfl := mem_singleton.1 ha
      have h₁ : (1 : Fin m).val = 1 := val_one_of_two_le hm2
      exact ite_eq_right (by rw [h₁]; decide)
  have hz := (cohomologous_cycle_iff (ω := ω) hm2 hn2 (subset_refl (edgeSet m)) x)
  obtain ⟨a, ha⟩ := exists_comapCochain_pointCochain (M := M) (ω := ω) (q := n - 2)
    (v := (⟨0, mem_insert_self _ _⟩ : edgeSet m)) hg
    (comapCell_mem_homCells (s := (⊤ : SimpleGraph (Fin n)).Adj) g) x
  have h₁ : IsCob _ ((comapCochains (⊤ : SimpleGraph (Fin n)).Adj M g hg).f (n - 2) z) := by
    have := (isCob_zsmul_iff a).2
      ((cohomologous_cycle_iff (ω := ω) hm2 hn2 (subset_univ _) x).2.2 h)
    exact Eq.mpr (congrArg (IsCob _) ha) this
  have h₂ := isCob_comapCochains_of_comp g hg (RelHom.id _) Function.injective_id F hF hz.1 h₁
  rw [comapCochains_id] at h₂
  obtain ⟨l, hl, h₃⟩ := hz.2.1 h₂
  -- the class of the edge
  have hz1 : (0 : Fin m) - 1 ∉ edgeSet m := fun h' => by
    have h₄ := val_zero_sub_one hm2
    rcases mem_insert.1 h' with h' | h'
    · rw [h'] at h₄
      simp at h₄
      omega
    · rw [mem_singleton.1 h'] at h₄
      have h₁ : (1 : Fin m).val = 1 := val_one_of_two_le hm2
      omega
  have hne : edgeSet m ≠ univ := fun h' => hz1 (h' ▸ mem_univ _)
  have hends : {0} ∈ (leftEnds (edgeSet m)).powerset :=
    mem_powerset.2 (singleton_subset_iff.2 (mem_leftEnds.2 ⟨mem_insert_self _ _, hz1, by
      rw [zero_add]
      exact mem_insert_of_mem (mem_singleton_self _)⟩))
  have h₅ := (hasArcBasis_cyclePlus (W := Fin n) (M := M) (ω := ω) hm (by rwa [Fintype.card_fin])
    hne).2 (Pi.single {0} x) l hl (by
      rw [sum_eq_single_of_mem _ hends fun Q _ hQ => by rw [Pi.single_eq_of_ne hQ, map_zero],
        Pi.single_eq_same, h₃, zero_add]) {0} hends
  rwa [Pi.single_eq_same] at h₅

/-- The function `0, 1, 2, 3, 4, 3, 4, …` with values in the vertices of `C_5`. -/
def foldValue (j : ℕ) : Fin 5 :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if j % 2 = 1 then 3 else 4

theorem foldValue_add_one (j : ℕ) :
    foldValue (j + 1) = foldValue j + 1 ∨ foldValue j = foldValue (j + 1) + 1 := by
  rcases j with _ | _ | _ | j
  · decide
  · decide
  · decide
  · have h : ∀ i : ℕ, foldValue (i + 3) = if i % 2 = 0 then 3 else 4 := fun i => by
      rw [foldValue, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hi : i % 2 = 0
      · rw [ite_eq_left hi, ite_eq_left (by omega)]
      · rw [ite_eq_right hi, ite_eq_right (by omega)]
    rw [show foldValue (j + 1 + 1 + 1 + 1) = _ from h (j + 1),
      show foldValue (j + 1 + 1 + 1) = _ from h j]
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj, ite_eq_right (by omega)]
      decide
    · rw [ite_eq_right hj, ite_eq_left (by omega)]
      decide

/-- The homomorphism from `C_m` to `C_5` for odd `m ≥ 5`: the first five vertices are mapped
identically, the others alternate between `3` and `4`. -/
def foldCycle (hm : 5 ≤ m) (hmo : Odd m) :
    (SimpleGraph.cycleGraph m).Adj →r (SimpleGraph.cycleGraph 5).Adj where
  toFun v := foldValue v.val
  map_rel' := by
    have key : ∀ v : Fin m,
        (SimpleGraph.cycleGraph 5).Adj (foldValue v.val) (foldValue (v + 1).val) := by
      intro v
      have h₁ := val_add_one' (by omega) v
      rw [cycleGraph_adj_iff (by omega)]
      by_cases h₃ : v.val + 1 = m
      · rw [ite_eq_left h₃] at h₁
        obtain ⟨k, hk⟩ := hmo
        have h₂ : foldValue v.val = 4 := by
          rw [foldValue, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
        rw [h₁, h₂]
        decide
      · rw [ite_eq_right h₃] at h₁
        rw [h₁]
        exact foldValue_add_one v.val
    intro a b h
    rcases (cycleGraph_adj_iff (by omega)).1 h with rfl | rfl
    · exact key a
    · exact (key b).symm

theorem foldCycle_zero (hm : 5 ≤ m) (hmo : Odd m) : foldCycle hm hmo 0 = 0 := by
  have h : (0 : Fin m).val = 0 := by simp
  change foldValue (0 : Fin m).val = 0
  rw [h]
  decide

theorem foldCycle_one (hm : 5 ≤ m) (hmo : Odd m) : foldCycle hm hmo 1 = 1 := by
  change foldValue (1 : Fin m).val = 1
  rw [val_one_of_two_le (by omega)]
  decide

end TopComb.JoinComplex
