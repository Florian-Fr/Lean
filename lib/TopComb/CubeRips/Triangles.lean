module

public import TopComb.CubeRips.Labels

/-! # The critical triangles in Lemma 7 of arXiv:2103.01040

For each decreasing triple of coordinates with its two upper coordinates
marked and both below the leading one there is a triangle, consisting
of its three two-element subsets. These are exactly the faces outside
the star cluster of the leading coordinate.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips.Labels

open Finset TauCeti.SetLike
variable {V : Type} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  {s : Finset ℕ} {t a b c : ℕ} (D : Labels K s t)

/-- The three edges joining the coordinates of a triple. -/
def tri (p : ℕ × ℕ × ℕ) : Finset V :=
  {D.edge p.1 p.2.1, D.edge p.1 p.2.2, D.edge p.2.1 p.2.2}

theorem tri_out (h : (a,b,c) ∈ triples s t) :
    D.tri (a,b,c) ∈ K ∧ options K D.roots (D.tri (a,b,c)) = ∅ ∧
      #(D.tri (a,b,c)) = 3 := by
  obtain ⟨ha,hb,hat,hba,hcb⟩ := mem_triples.mp h
  obtain ⟨h₁,e₁⟩ := D.realize a ha b hba
  obtain ⟨h₂,e₂⟩ := D.realize a ha c (hcb.trans hba)
  obtain ⟨h₃,e₃⟩ := D.realize b hb c hcb
  have hface : D.tri (a,b,c) ∈ K := by
    rw [tri,D.face]
    simp only [insert_nonempty,mem_insert,mem_singleton,true_and]
    constructor
    · rintro x (rfl|rfl|rfl) <;> assumption
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) <;>
      simp only [e₁,e₂,e₃,mem_insert,mem_singleton]
    all_goals first | exact ⟨a,by tauto,by tauto⟩ | exact ⟨b,by tauto,by tauto⟩
                      | exact ⟨c,by tauto,by tauto⟩
  refine ⟨hface,?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hr,hx⟩ := mem_options.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have he := (D.realize _ D.top _ (mem_range.mp hi)).2
    have hi' := ((D.face _).mp hx).2.2 _ (mem_insert_self _ _)
    have p := hi' (D.edge a b) (by simp [tri])
    have q := hi' (D.edge a c) (by simp [tri])
    have r := hi' (D.edge b c) (by simp [tri])
    simp only [he,e₁,e₂,e₃,mem_insert,mem_singleton] at p q r
    grind
  · have h₄ : D.edge a b ≠ D.edge a c := by
      intro h'
      have := show b ∈ D.lab (D.edge a b) by rw [e₁]; simp
      rw [h',e₂,mem_insert,mem_singleton] at this
      omega
    have h₅ (x) (h' : a ∈ D.lab x) : x ≠ D.edge b c := by
      rintro rfl
      rw [e₃,mem_insert,mem_singleton] at h'
      omega
    exact card_triple_eq_three_iff.mpr
      ⟨h₄,h₅ _ (by rw [e₁]; simp),h₅ _ (by rw [e₂]; simp)⟩

theorem out_tri {σ : Finset V} (h : σ ∈ K) (h' : options K D.roots σ = ∅) :
    σ ∈ (triples s t).image D.tri := by
  obtain ⟨hn,hA,hI⟩ := (D.face _).mp h
  obtain ⟨ht,hn'⟩ := D.outside h h'
  obtain ⟨a,b,c,hcb,hba,⟨x,hx,ex⟩,⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩ :=
    triangle_of_pairs (L := D.lab) hn
    (fun _ hx => D.pair_size (hA _ hx)) hI hn'
  have ha := D.upper hba (hA _ hx) ex
  have hb := D.upper hcb (hA _ hz) ez
  have hat := lt_of_le_of_ne (D.high _ ha) (fun he => ht _ hx (by rw [ex]; simp [he]))
  refine mem_image.mpr ⟨(a,b,c),mem_triples.mpr ⟨ha,hb,hat,hba,hcb⟩,?_⟩
  have eq (i j : ℕ) (hi : i ∈ s) (hj : j < i) {v : V} (hv : v ∈ σ)
      (he : D.lab v = {i,j}) : D.edge i j = v :=
    D.unique _ _ (D.realize i hi j hj).1 (hA _ hv) ((D.realize i hi j hj).2.trans he.symm)
  rw [tri]
  change ({D.edge a b,D.edge a c,D.edge b c} : Finset V) = σ
  apply Subset.antisymm
  · rw [eq _ _ ha hba hx ex,eq _ _ ha (hcb.trans hba) hy ey,eq _ _ hb hcb hz ez]
    exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  intro v hv
  have h₁ := hI _ hv _ hx
  have h₂ := hI _ hv _ hy
  have h₃ := hI _ hv _ hz
  rw [ex] at h₁
  rw [ey] at h₂
  rw [ez] at h₃
  rcases subset_triangle hcb hba (D.pair_size (hA _ hv)) h₁ h₂ h₃ with hh|hh|hh
  · exact mem_insert.mpr (.inl (eq _ _ ha hba hv hh).symm)
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (eq _ _ ha (hcb.trans hba) hv hh).symm)))
  exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_singleton.mpr
    (eq _ _ hb hcb hv hh).symm))))

theorem tri_injective : Set.InjOn D.tri (triples s t) := by
  have coord (i j k : ℕ) (h : (i,j,k) ∈ triples s t) (u : ℕ) :
      u ∈ (D.tri (i,j,k)).biUnion D.lab ↔ u = i ∨ u = j ∨ u = k := by
    obtain ⟨hi,hj,_,hji,hkj⟩ := mem_triples.mp h
    simp [tri,(D.realize i hi j hji).2,(D.realize i hi k (hkj.trans hji)).2,
      (D.realize j hj k hkj).2]
  rintro ⟨i,j,k⟩ h ⟨i',j',k'⟩ h' he
  have hcoord (a : ℕ) : (a = i ∨ a = j ∨ a = k) ↔ (a = i' ∨ a = j' ∨ a = k') := by
    rw [← coord _ _ _ h,← coord _ _ _ h',he]
  obtain ⟨_,_,_,_,_⟩ := mem_triples.mp h
  obtain ⟨_,_,_,_,_⟩ := mem_triples.mp h'
  have := hcoord i
  have := hcoord j
  have := hcoord k
  grind

end TopComb.CubeRips.Labels
