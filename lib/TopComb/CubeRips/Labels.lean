module

public import TopComb.CubeRips.Pairs

/-! # The graph of labels in a hypercube link

The label graph for Lemma 7 of arXiv:2103.01040 has one vertex per
two-element subset whose larger member is a set bit. Two vertices
are joined when the pairs meet. The leading bit determines a simplex.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset TauCeti.SetLike

variable {V : Type}

/-- A labelling of a complex by intersecting pairs. -/
structure Labels (K : PreAbstractSimplicialComplex V) (s : Finset ℕ) (t : ℕ) where
  top : t ∈ s
  pos : 0 < t
  high : ∀ a ∈ s, a ≤ t
  /-- Vertices occurring in the complex. -/
  active : V → Prop
  /-- The pair of positions labelling each active vertex. -/
  lab : V → Finset ℕ
  /-- The vertex realizing a pair with larger position in the marked set. -/
  edge : ℕ → ℕ → V
  sound : ∀ x, active x → ∃ a ∈ s, ∃ b < a, lab x = {a,b}
  realize : ∀ a ∈ s, ∀ b < a, active (edge a b) ∧ lab (edge a b) = {a,b}
  unique : ∀ x y, active x → active y → lab x = lab y → x = y
  face : ∀ σ : Finset V, σ ∈ K ↔ σ.Nonempty ∧
    (∀ x ∈ σ, active x) ∧ ∀ x ∈ σ, ∀ y ∈ σ, ∃ i ∈ lab x, i ∈ lab y

namespace Labels

variable {K : PreAbstractSimplicialComplex V} {s : Finset ℕ} {t : ℕ} (D : Labels K s t)

theorem pair_size {x : V} (hx : D.active x) : #(D.lab x) = 2 := by
  obtain ⟨a,_,b,hb,he⟩ := D.sound x hx
  simp [he,hb.ne']

theorem bound {x : V} (hx : D.active x) {a : ℕ} (ha : a ∈ D.lab x) : a ≤ t := by
  obtain ⟨i,hi,j,hj,he⟩ := D.sound x hx
  rw [he,mem_insert,mem_singleton] at ha
  have := D.high i hi
  omega

theorem upper {a b : ℕ} (h : b < a) {x : V} (hx : D.active x)
    (he : D.lab x = {a,b}) : a ∈ s := by
  obtain ⟨i,hi,j,hj,he'⟩ := D.sound x hx
  have hm : a ∈ ({i,j} : Finset ℕ) := by rw [← he',he]; simp
  have hm' : i ∈ ({a,b} : Finset ℕ) := by rw [← he,he']; simp
  simp only [mem_insert,mem_singleton] at hm hm'
  rwa [show a = i by omega]

variable [DecidableEq V]

/-- The simplex of all pairs through the leading bit. -/
def roots : Finset V := (range t).image (D.edge t)

theorem root_iff {x : V} : x ∈ D.roots ↔ D.active x ∧ t ∈ D.lab x := by
  constructor
  · rintro hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := D.realize _ D.top b (mem_range.mp hb)
    exact ⟨h₁,by rw [h₂]; simp⟩
  rintro ⟨hx,hm⟩
  obtain ⟨a,ha,b,hb,he⟩ := D.sound x hx
  rw [he,mem_insert,mem_singleton] at hm
  have := D.high a ha
  have h' : a = t := by omega
  subst a
  obtain ⟨h₁,h₂⟩ := D.realize _ D.top b hb
  exact mem_image.mpr ⟨b,mem_range.mpr hb,D.unique _ _ h₁ hx (h₂.trans he.symm)⟩

theorem root_single {x : V} (hx : x ∈ D.roots) : ({x} : Finset V) ∈ K := by
  obtain ⟨h₁,h₂⟩ := D.root_iff.mp hx
  rw [D.face]
  simp only [singleton_nonempty,mem_singleton,forall_eq,true_and]
  exact ⟨h₁,t,h₂,h₂⟩

theorem append {σ : Finset V} (h : σ ∈ K) {x : V} (hx : D.active x)
    (hy : ∀ y ∈ σ, ∃ i ∈ D.lab x, i ∈ D.lab y) : insert x σ ∈ K := by
  obtain ⟨_,hA,hI⟩ := (D.face _).mp h
  rw [D.face]
  refine ⟨insert_nonempty _ _,fun y hm => ?_,fun y hm z hz => ?_⟩
  · rcases mem_insert.mp hm with rfl|h'
    · exact hx
    exact hA _ h'
  rcases mem_insert.mp hm with rfl|h' <;> rcases mem_insert.mp hz with rfl|h''
  · obtain ⟨a,_,b,_,he⟩ := D.sound _ hx
    exact ⟨a,by rw [he]; simp,by rw [he]; simp⟩
  · exact hy _ h''
  · obtain ⟨i,h₁,h₂⟩ := hy _ h'
    exact ⟨i,h₂,h₁⟩
  exact hI _ h' _ h''

theorem compatible : Compatible K D.roots := by
  intro σ x hx y hy
  obtain ⟨hx,hx'⟩ := mem_options.mp hx
  obtain ⟨hy,hy'⟩ := mem_options.mp hy
  refine D.append hy' (D.root_iff.mp hx).1 ?_
  intro v hv
  rcases mem_insert.mp hv with rfl|h'
  · exact ⟨t,(D.root_iff.mp hx).2,(D.root_iff.mp hy).2⟩
  exact ((D.face _).mp hx').2.2 _ (mem_insert_self _ _) _ (mem_insert_of_mem h')

theorem outside {σ : Finset V} (hf : σ ∈ K) (hn : options K D.roots σ = ∅) :
    (∀ x ∈ σ, t ∉ D.lab x) ∧ (∀ i, ∃ x ∈ σ, i ∉ D.lab x) := by
  obtain ⟨hσ,hA,_⟩ := (D.face _).mp hf
  have ht (x) (hx : x ∈ σ) (h : t ∈ D.lab x) : False := by
    have : x ∈ options K D.roots σ :=
      mem_options.mpr ⟨D.root_iff.mpr ⟨hA _ hx,h⟩,by rwa [insert_eq_of_mem hx]⟩
    simp [hn] at this
  refine ⟨ht,fun i => ?_⟩
  by_contra! h
  obtain ⟨x,hx⟩ := hσ
  have hi : i < t := lt_of_le_of_ne (D.bound (hA _ hx) (h _ hx))
    (fun he => ht _ hx (he ▸ h _ hx))
  obtain ⟨ha,he⟩ := D.realize t D.top i hi
  have : D.edge t i ∈ options K D.roots σ := mem_options.mpr
    ⟨D.root_iff.mpr ⟨ha,by rw [he]; simp⟩,
      D.append hf ha fun y hy => ⟨i,by rw [he]; simp,h _ hy⟩⟩
  simp [hn] at this

end Labels
end TopComb.CubeRips
