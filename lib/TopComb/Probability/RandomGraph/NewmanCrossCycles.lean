module

public import TopComb.Simplicial.Homology.CollapseHomology
public import TopComb.Probability.RandomGraph.ActualCrosspolytopeRank

/-!
# Fundamental cycles of boundaries of cross-polytopes over a commutative ring

For an embedding `f` of the vertices `(i, ±)` of the `(d+1)`-dimensional cross-polytope, the
chain `crossCycle R f` is the sum of the oriented simplices `[f (0, ε₀), …, f (d, ε_d)]` over all
sign vectors `ε`, with the coefficient `ε₀ ⋯ ε_d`. It is a cycle (`bd_crossCycle`), it is
supported on the facets of the boundary (`crossCycle_support`), and its coefficient at each facet
is `1` or `-1` (`crossCycle_coeff`). So it is a fundamental cycle of this triangulated sphere.

If the faces with more than `d` vertices of a family `T` are the facets of vertex-disjoint
boundaries of cross-polytopes, then these cycles form a basis of the `d`-cycles of `T`, and of
the reduced homology of every family that has the same homology as `T`
(`exists_basis_crossCycle`).
-/

@[expose] public section
noncomputable section

open Set Finset Finsupp Function TopComb.SetChain
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [LinearOrder V] (R : Type*) [CommRing R]

/-- The sign `ε₀ ⋯ ε_d` of a choice of one vertex in each pair, where `true` stands for `-1`. -/
def crossSign {d : ℕ} (c : Fin (d + 1) → Bool) : R := ∏ i, if c i then -1 else 1

/-- The chosen vertices `f (0, c 0), …, f (d, c d)` in this order. -/
def crossList {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d + 1) → Bool) : List V :=
  List.ofFn fun i => f (i, c i)

/-- The fundamental cycle of the boundary of a cross-polytope: the signed sum of its oriented
facets. -/
def crossCycle {d : ℕ} (f : CrossVertex d ↪ V) : Finset V →₀ R :=
  ∑ c : Fin (d + 1) → Bool, crossSign R c • oriented R (crossList f c)

omit [LinearOrder V] in
theorem nodup_crossList {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d + 1) → Bool) :
    (crossList f c).Nodup :=
  List.nodup_ofFn.2 fun _ _ h => congrArg Prod.fst (f.injective h)

theorem toFinset_crossList {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d + 1) → Bool) :
    (crossList f c).toFinset = crosspolytopeFacet f c := by
  ext x
  rw [List.mem_toFinset, crossList, List.mem_ofFn, crosspolytopeFacet, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

theorem crossSign_update {d : ℕ} (c : Fin (d + 1) → Bool) (i : Fin (d + 1)) :
    crossSign R (Function.update c i (!c i)) = -crossSign R c := by
  unfold crossSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (a := i) _ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self]
  cases c i <;> simp

theorem crossSign_eq_or {d : ℕ} (c : Fin (d + 1) → Bool) :
    crossSign R c = 1 ∨ crossSign R c = -1 := by
  unfold crossSign
  refine Finset.prod_induction _ (fun r : R => r = 1 ∨ r = -1) ?_ (Or.inl rfl) fun i _ => ?_
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  · split_ifs <;> simp

omit [LinearOrder V] in
theorem crossList_update_eraseIdx {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d + 1) → Bool)
    (i : Fin (d + 1)) (b : Bool) :
    (crossList f (Function.update c i b)).eraseIdx i = (crossList f c).eraseIdx i := by
  apply List.ext_getElem
  · simp [crossList, List.length_eraseIdx]
  · intro k h1 h2
    simp only [crossList, List.getElem_eraseIdx, List.getElem_ofFn]
    split_ifs with h
    · rw [Function.update_of_ne]
      exact fun he => absurd (congrArg Fin.val he) (by simp; omega)
    · rw [Function.update_of_ne]
      exact fun he => absurd (congrArg Fin.val he) (by simp; omega)

/-- The fundamental cycle has zero boundary. -/
theorem bd_crossCycle {d : ℕ} (f : CrossVertex d ↪ V) : bd R (crossCycle R f) = 0 := by
  rw [crossCycle, map_sum]
  have h : ∀ c : Fin (d + 1) → Bool, bd R (crossSign R c • oriented R (crossList f c)) =
      ∑ j : Fin (d + 1), crossSign R c • (-1 : R) ^ (j : ℕ) •
        oriented R ((crossList f c).eraseIdx j) := by
    intro c
    rw [map_smul, bd_oriented R (nodup_crossList f c), Finset.smul_sum,
      show (crossList f c).length = d + 1 by simp [crossList], Finset.sum_range]
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine Finset.sum_involution (fun c _ => Function.update c j (!c j)) ?_ ?_ ?_ ?_
  · intro c _
    rw [crossSign_update, crossList_update_eraseIdx, neg_smul, add_neg_cancel]
  · intro c _ _ he
    have := congrFun he j
    rw [Function.update_self] at this
    cases hc : c j <;> simp [hc] at this
  · exact fun _ _ => Finset.mem_univ _
  · intro c _
    simp

/-- The fundamental cycle is supported on the facets. -/
theorem crossCycle_support {d : ℕ} (f : CrossVertex d ↪ V) {s : Finset V}
    (hs : crossCycle R f s ≠ 0) : ∃ c, s = crosspolytopeFacet f c := by
  rw [crossCycle, Finsupp.finsetSum_apply] at hs
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  refine ⟨c, ?_⟩
  by_contra h
  rw [← toFinset_crossList] at h
  exact hc (by rw [Finsupp.smul_apply, oriented_apply_of_ne R h, smul_zero])

/-- Different choices of signs give different facets. -/
theorem crosspolytopeFacet_injective {d : ℕ} (f : CrossVertex d ↪ V) :
    Function.Injective (crosspolytopeFacet f) := by
  intro b c h
  funext i
  exact crossFacet_axis_sign f c (h ▸ mem_crosspolytopeFacet_axis f b i)

/-- The coefficient of the fundamental cycle at every facet is `1` or `-1`. -/
theorem crossCycle_coeff {d : ℕ} (f : CrossVertex d ↪ V) (c : Fin (d + 1) → Bool) :
    crossCycle R f (crosspolytopeFacet f c) = 1 ∨
      crossCycle R f (crosspolytopeFacet f c) = -1 := by
  have h : crossCycle R f (crosspolytopeFacet f c) =
      crossSign R c * oriented R (crossList f c) (crossList f c).toFinset := by
    rw [crossCycle, Finsupp.finsetSum_apply, Finset.sum_eq_single c]
    · rw [Finsupp.smul_apply, smul_eq_mul, toFinset_crossList]
    · intro b _ hb
      rw [Finsupp.smul_apply, oriented_apply_of_ne R, smul_zero]
      rw [toFinset_crossList]
      exact fun he => hb (crosspolytopeFacet_injective f he).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h]
  rcases crossSign_eq_or R c with h1 | h1 <;>
    rcases oriented_apply_toFinset_eq_or R (nodup_crossList f c) with h2 | h2 <;>
    simp [h1, h2]

theorem crossCycle_mem_cycles {d : ℕ} {T : Set (Finset V)} (f : CrossVertex d ↪ V)
    (h : ∀ c, crosspolytopeFacet f c ∈ T) : crossCycle R f ∈ cycles R T d := by
  refine mem_cycles.2 ⟨(supp_iff R).2 fun s hs => ?_, bd_crossCycle R f⟩
  obtain ⟨c, rfl⟩ := crossCycle_support R f hs
  exact ⟨h c, crosspolytopeFacet_card f c⟩

section Disjoint

variable {R} {ι : Type} {d : ℕ} {T : Set (Finset V)} {rep : ι → (CrossVertex d ↪ V)}

/-- If the coefficient of a cycle of `T` vanishes at a facet, it vanishes at the facets that
differ from it in one vertex. -/
theorem cycle_apply_update_eq_zero (hd : 0 < d)
    (hdis : Pairwise fun i j => Disjoint (Set.range (rep i)) (Set.range (rep j)))
    (hT : ∀ s ∈ T, d < s.card → ∃ i c, s = crosspolytopeFacet (rep i) c)
    {z : Finset V →₀ R} (hz : z ∈ cycles R T d) (i : ι) (c : Fin (d + 1) → Bool)
    (j : Fin (d + 1)) (h0 : z (crosspolytopeFacet (rep i) c) = 0) :
    z (crosspolytopeFacet (rep i) (Function.update c j (!c j))) = 0 := by
  obtain ⟨hz1, hz2⟩ := mem_cycles.1 hz
  set c' := Function.update c j (!c j) with hc'
  set ρ := (crosspolytopeFacet (rep i) c').erase (rep i (j, c' j)) with hρ
  have hmem := mem_crosspolytopeFacet_axis (rep i) c' j
  have hcard : ρ.card = d := by
    rw [hρ, Finset.card_erase_of_mem hmem, crosspolytopeFacet_card]
    omega
  have hax : ∀ k, k ≠ j → rep i (k, c k) ∈ ρ := by
    intro k hk
    refine Finset.mem_erase.2 ⟨fun h => hk (congrArg Prod.fst ((rep i).injective h)), ?_⟩
    have := mem_crosspolytopeFacet_axis (rep i) c' k
    rwa [hc', Function.update_of_ne hk, ← hc'] at this
  have huniq : ∀ s, z s ≠ 0 → ρ ⊂ s → s = crosspolytopeFacet (rep i) c' := by
    intro s hs hρs
    obtain ⟨hsT, hsc⟩ := (supp_iff R).1 hz1 s hs
    obtain ⟨i', b, rfl⟩ := hT s hsT (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (hcard ▸ hd)
    have hii : i' = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdis hne) (crossFacet_subset_range _ b (hρs.subset hx))
        (crossFacet_subset_range _ c' (Finset.mem_of_mem_erase hx))
    subst hii
    have hb : ∀ k, k ≠ j → b k = c k := fun k hk =>
      (crossFacet_axis_sign (rep i') b (hρs.subset (hax k hk))).symm
    have hbj : b j ≠ c j := by
      intro h
      have : b = c := funext fun k => if hk : k = j then hk ▸ h else hb k hk
      exact hs (this ▸ h0)
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk
      rw [hc', Function.update_self]
      cases h1 : b k <;> cases h2 : c k <;> simp_all
    · rw [hc', Function.update_of_ne hk, hb k hk]
  have hbd := bd_apply_of_unique huniq
  rw [hz2, Finsupp.zero_apply] at hbd
  have hu := isUnit_bdFace_apply (R := R) (Finset.erase_ssubset hmem)
    (by rw [← hρ, hcard, crosspolytopeFacet_card])
  exact hu.mul_left_eq_zero.1 hbd.symm

/-- A cycle of `T` that vanishes at one facet of each boundary is zero. -/
theorem cycle_eq_zero_of_apply_eq_zero (hd : 0 < d)
    (hdis : Pairwise fun i j => Disjoint (Set.range (rep i)) (Set.range (rep j)))
    (hT : ∀ s ∈ T, d < s.card → ∃ i c, s = crosspolytopeFacet (rep i) c)
    {z : Finset V →₀ R} (hz : z ∈ cycles R T d)
    (h0 : ∀ i, z (crosspolytopeFacet (rep i) fun _ => false) = 0) : z = 0 := by
  have key : ∀ i (c : Fin (d + 1) → Bool) (S : Finset (Fin (d + 1))),
      z (crosspolytopeFacet (rep i) fun j => if j ∈ S then c j else false) = 0 := by
    intro i c S
    induction S using Finset.induction_on with
    | empty => simpa using h0 i
    | insert j S hj ih =>
      cases hcj : c j with
      | false =>
        convert ih using 3
        funext k
        by_cases hk : k = j
        · subst hk; simp [hj, hcj]
        · simp [hk]
      | true =>
        have := cycle_apply_update_eq_zero hd hdis hT hz i _ j ih
        convert this using 3
        funext k
        by_cases hk : k = j
        · subst hk; simp [hj, hcj]
        · simp [hk]
  ext s
  by_contra hs
  obtain ⟨hsT, hsc⟩ := (supp_iff R).1 (mem_cycles.1 hz).1 s hs
  obtain ⟨i, c, rfl⟩ := hT s hsT (by omega)
  exact hs (by simpa using key i c Finset.univ)

/-- The fundamental cycle of one boundary vanishes at the facets of a disjoint one. -/
theorem crossCycle_apply_of_disjoint {f g : CrossVertex d ↪ V}
    (h : Disjoint (Set.range f) (Set.range g)) (c : Fin (d + 1) → Bool) :
    crossCycle R f (crosspolytopeFacet g c) = 0 := by
  by_contra hn
  obtain ⟨b, hb⟩ := crossCycle_support R f hn
  exact Set.disjoint_left.1 h
    (crossFacet_subset_range f b (hb ▸ mem_crosspolytopeFacet_axis g c 0)) ⟨_, rfl⟩

/-- **Fundamental cycles as a basis.** Let the faces of `T` with more than `d` vertices be the
facets of finitely many vertex-disjoint boundaries of cross-polytopes, and let the inclusion of
`T` into `S` be an isomorphism on homology. Then the classes of the fundamental cycles form a
basis of `H_d(S; R)`. -/
theorem exists_basis_crossCycle [Finite ι] (hd : 0 < d) {S : Set (Finset V)}
    (hST : SameHomology R S T)
    (hdis : Pairwise fun i j => Disjoint (Set.range (rep i)) (Set.range (rep j)))
    (hT : ∀ s ∈ T, d < s.card → ∃ i c, s = crosspolytopeFacet (rep i) c)
    (hrep : ∀ i c, crosspolytopeFacet (rep i) c ∈ T) :
    ∃ b : Module.Basis ι R (RedHom R S d), ∀ i, b i = homClass R S d
      ⟨crossCycle R (rep i), crossCycle_mem_cycles R _ fun c => hST.subset (hrep i c)⟩ := by
  have := Fintype.ofFinite ι
  let base (i : ι) := crosspolytopeFacet (rep i) fun _ => false
  let cyc (i : ι) : cycles R S d :=
    ⟨crossCycle R (rep i), crossCycle_mem_cycles R _ fun c => hST.subset (hrep i c)⟩
  have hcycT (i : ι) : crossCycle R (rep i) ∈ cycles R T d :=
    crossCycle_mem_cycles R _ (hrep i)
  have hne (i j : ι) (h : i ≠ j) : crossCycle R (rep i) (base j) = 0 :=
    crossCycle_apply_of_disjoint (hdis h) _
  have hbT : ∀ x ∈ boundaries R T d, x = 0 := by
    rintro _ ⟨c, hc, rfl⟩
    have : c = 0 := by
      ext s
      by_contra hs
      obtain ⟨hsT, hsc⟩ := (supp_iff R).1 hc s hs
      obtain ⟨i, b, rfl⟩ := hT s hsT (by omega)
      rw [crosspolytopeFacet_card] at hsc
      omega
    rw [this, map_zero]
  have hli : LinearIndependent R fun i => homClass R S d (cyc i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h1 : homClass R S d (∑ j, a j • cyc j) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using ha
    rw [homClass_eq_zero_iff] at h1
    have h2 : ((∑ j, a j • cyc j : cycles R S d) : Finset V →₀ R) =
        ∑ j, a j • crossCycle R (rep j) := by simp [cyc]
    rw [h2] at h1
    have h3 := hbT _ (hST.boundary d _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (a j) (hcycT j)) h1)
    have h4 := DFunLike.congr_fun h3 (base i)
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i
      (fun j _ hj => by rw [Finsupp.smul_apply, hne j i hj, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Finsupp.smul_apply, Finsupp.zero_apply] at h4
    rcases crossCycle_coeff R (rep i) fun _ => false with h | h
    · simpa [base, h] using h4
    · simpa [base, h] using h4
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun i => homClass R S d (cyc i)) := by
    intro x _
    obtain ⟨z, rfl⟩ := homClass_surjective d x
    obtain ⟨w, hw, hzw⟩ := hST.exists_cycle d z z.2
    let a (i : ι) : R := w (base i) * crossCycle R (rep i) (base i)
    have hw' : w - ∑ i, a i • crossCycle R (rep i) = 0 := by
      refine cycle_eq_zero_of_apply_eq_zero hd hdis hT (sub_mem hw (Submodule.sum_mem _
        fun j _ => Submodule.smul_mem _ (a j) (hcycT j))) fun i => ?_
      change (w - ∑ i, a i • crossCycle R (rep i)) (base i) = 0
      rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single i
        (fun j _ hj => by rw [Finsupp.smul_apply, hne j i hj, smul_zero])
        (fun h => absurd (Finset.mem_univ _) h), Finsupp.smul_apply]
      rcases crossCycle_coeff R (rep i) fun _ => false with h | h
      · simp [a, base, h]
      · simp [a, base, h]
    have hzc : homClass R S d z = ∑ i, a i • homClass R S d (cyc i) := by
      simp only [← map_smul]
      rw [← map_sum, homClass_eq_iff]
      have h2 : ((∑ j, a j • cyc j : cycles R S d) : Finset V →₀ R) =
          ∑ j, a j • crossCycle R (rep j) := by simp [cyc]
      rw [h2, ← sub_eq_zero.1 hw']
      exact hzw
    rw [hzc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun i => Module.Basis.mk_apply hli hsp i⟩

end Disjoint

end TopComb.RandomGraph
