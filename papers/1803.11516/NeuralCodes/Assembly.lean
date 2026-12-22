module

public import NeuralCodes.CollapseWedge

/-!
# Collapses of finite assemblies of complexes

A rank function orders the collapses of a finite family of summands. Each collapse fixes all
faces shared with summands of equal or higher rank. In the other direction, a collapse that
destroys a subcomplex has a first elementary step that does so.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {V I : Type*} {M : PreAbstractSimplicialComplex V}

/-- A face belongs to a union if it belongs to some summand. -/
theorem mem_assembly {J : Sort*} {K : J → PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ ⨆ i, K i ↔ ∃ i, σ ∈ K i := by
  change σ ∈ ⋃ A ∈ Set.range K, A.faces ↔ _
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨_, ⟨i, e⟩, h⟩ => ⟨i, e.symm ▸ h⟩, fun ⟨i, h⟩ => ⟨K i, ⟨i, rfl⟩, h⟩⟩

/-- Perform collapses in order of increasing rank. Each target is absorbed by the fixed
subcomplex together with the summands of strictly higher rank. -/
theorem schedule [Finite I] {K L : I → PreAbstractSimplicialComplex V}
    (r : I → ℕ) (h : ∀ i, CollapsesTo (K i) (L i)) (hM : ∀ i, K i ⊓ M ≤ L i)
    (hd : ∀ i j, i ≠ j → r i ≤ r j → K i ⊓ K j ≤ L i)
    (hL : ∀ i, L i ≤ M ⊔ ⨆ (j : I) (_ : r i < r j), K j) :
    CollapsesTo ((⨆ i, K i) ⊔ M) M := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, (∀ i ∈ s, ∀ j, r i < r j → j ∈ s) →
      CollapsesTo ((⨆ i ∈ s, K i) ⊔ M) M by
    simpa using this univ (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases hne : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image s r hne
      have above : ∀ k ∈ s, ∀ j, r k < r j → j ∈ s.erase i := by
        intro k hk j hkj
        exact mem_erase.mpr ⟨fun hji => (hmin k hk).not_gt (hji ▸ hkj), hs k hk j hkj⟩
      let T := (⨆ j ∈ s.erase i, K j) ⊔ M
      have hT : CollapsesTo T M :=
        ih _ (erase_ssubset hi) fun k hk => above k (mem_of_mem_erase hk)
      have hfix : K i ⊓ T ≤ L i := by
        intro σ hσ
        obtain ⟨h₁, h₂⟩ := mem_inf.mp hσ
        rcases h₂ with ht | hm
        · obtain ⟨j, hj⟩ := mem_assembly.mp ht
          obtain ⟨hej, hj⟩ := mem_assembly.mp hj
          obtain ⟨hji, hjs⟩ := mem_erase.mp hej
          exact hd i j hji.symm (hmin j hjs) ⟨h₁, hj⟩
        · exact hM i ⟨h₁, hm⟩
      have hle : L i ≤ T := by
        refine (hL i).trans (sup_le le_sup_right ?_)
        refine iSup_le fun j => iSup_le fun hij => le_trans ?_ le_sup_left
        exact le_iSup₂_of_le j (above i hi j hij) le_rfl
      have step := extend_collapse (h i) hfix
      rw [sup_eq_right.mpr hle] at step
      rw [← insert_erase hi, Finset.iSup_insert, sup_assoc]
      exact step.trans hT
    · simp [not_nonempty_iff_eq_empty.mp hne]
      exact CollapsesTo.refl _

/-- A finite family of collapses that fix the common faces gives a collapse of the union,
relative to a subcomplex meeting each summand only in faces fixed by its collapse. -/
theorem assemble [Finite I] {K L : I → PreAbstractSimplicialComplex V}
    (h : ∀ i, CollapsesTo (K i) (L i)) (hM : ∀ i, K i ⊓ M ≤ L i)
    (hd : ∀ i j, i ≠ j → K i ⊓ K j ≤ L i) :
    CollapsesTo ((⨆ i, K i) ⊔ M) ((⨆ i, L i) ⊔ M) := by
  have hfix : ∀ i, K i ⊓ ((⨆ j, L j) ⊔ M) ≤ L i := by
    intro i σ hσ
    obtain ⟨h₁, h₂⟩ := mem_inf.mp hσ
    rcases h₂ with hs | hm
    · obtain ⟨j, hj⟩ := mem_assembly.mp hs
      by_cases e : i = j
      · exact e.symm ▸ hj
      exact hd i j e ⟨h₁, (h j).le hj⟩
    · exact hM i ⟨h₁, hm⟩
  have hle : (⨆ i, L i) ≤ ⨆ i, K i := iSup_mono fun i => (h i).le
  have he := schedule (fun _ => 0) h hfix (fun i j hij _ => hd i j hij)
    (fun i => ((le_iSup L i).trans le_sup_left).trans le_sup_left)
  rw [← sup_assoc, sup_eq_left.mpr hle] at he
  exact he

/-- Collapse pendant edges, allowing several to attach at the same vertex. -/
theorem attach_leaves [DecidableEq V] [Finite I] {f g : I → V} (hf : Function.Injective f)
    (hnew : ∀ i, {f i} ∉ M) (hg : ∀ i, {g i} ∈ M) :
    CollapsesTo ((⨆ i, simplex {f i, g i}) ⊔ M) M := by
  have fixed : ∀ i, ∀ N : PreAbstractSimplicialComplex V, {f i} ∉ N →
      simplex {f i, g i} ⊓ N ≤ point (g i) := by
    intro i N hn σ hσ
    obtain ⟨he, hN⟩ := mem_inf.mp hσ
    obtain ⟨hne, hs⟩ := mem_simplex.mp he
    have hn' : f i ∉ σ := fun hmem => hn ((N.isRelLowerSet_faces hN).2
      (singleton_subset_iff.mpr hmem) (singleton_nonempty _))
    rw [subset_insert_iff_of_notMem hn'] at hs
    exact mem_point.mpr ((subset_singleton_iff.mp hs).resolve_left hne.ne_empty)
  have h : ∀ i, CollapsesTo (simplex {f i, g i}) (point (g i)) :=
    fun _ => collapsesTo_point_simplex (by simp)
  have hle : (⨆ i, point (g i)) ≤ M := iSup_le fun i => point_le_iff.mpr (hg i)
  have hd : ∀ i j, i ≠ j → simplex {f i, g i} ⊓ simplex {f j, g j} ≤ point (g i) := by
    intro i j hij
    apply fixed
    intro hmem
    rcases mem_insert.mp (singleton_mem_simplex.mp hmem) with eq | heq
    · exact hij (hf eq)
    · exact hnew i ((mem_singleton.mp heq).symm ▸ hg j)
  simpa only [sup_eq_right.mpr hle] using assemble h (fun i => fixed i M (hnew i)) hd

/-- Locate a first elementary collapse removing a face of a designated subcomplex. -/
theorem first_loss {K L D : PreAbstractSimplicialComplex V}
    (h : CollapsesTo K L) (hK : D ≤ K) (hL : ¬ D ≤ L) :
    ∃ X Y, CollapsesTo K X ∧ ElementaryCollapsesTo X Y ∧ D ≤ X ∧ ¬ D ≤ Y := by
  induction h using CollapsesTo.trans_induction_on with
  | refl => exact (hL hK).elim
  | single h => exact ⟨_, _, CollapsesTo.refl _, h, hK, hL⟩
  | @trans K B L h₁ _ ih₁ ih₂ =>
    by_cases hb : D ≤ B
    · obtain ⟨X, Y, hx, hy, hdx, hdy⟩ := ih₂ hb hL
      exact ⟨X, Y, h₁.trans hx, hy, hdx, hdy⟩
    exact ih₁ hK hb

end NeuralCodes.SAT
