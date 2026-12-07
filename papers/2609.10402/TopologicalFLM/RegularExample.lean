module

public import TopologicalFLM.Hemispheres

@[expose] public section
noncomputable section
open Set Topology Metric
namespace TopologicalFLM.Hemispheres

open Examples
variable {n : ℕ}
local instance : CWComplex (univ : Set (Sphere n)) := cw n
theorem finite (n : ℕ) : RelCWComplex.Finite (univ : Set (Sphere n)) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨n+1,fun _ hm => ⟨fun c =>
    absurd (show Label n _ from c).1.down (by omega)⟩⟩
  finite_cell m := inferInstanceAs (Finite (Label n m))
theorem embedded (m : ℕ) (c : CW.Cell (Sphere n) m) : IsEmbedding (CW.characteristic c) := by
  let i : Label n m := c
  have hinj : Function.Injective (CW.characteristic c) := by
    intro x y h
    change param (idx i) i.2 x.val = param (idx i) i.2 y.val at h
    exact Subtype.ext ((left (idx i) i.2 _ x.2).symm.trans ((congrArg (inv (idx i) i.2) h).trans
      (left (idx i) i.2 _ y.2)))
  exact ((RelCWComplex.continuousOn m c).domRestrict.isClosedEmbedding hinj).isEmbedding

theorem caps (S : Set (Sphere n)) : S ∈ CW.closedCells _ ↔ ∃ (i : Fin (n+1)) (b : Bool), cap i b = S := by
  constructor
  · rintro ⟨m,c,rfl⟩
    let j : Label n m := c
    exact ⟨idx j,j.2,(image_closed _ _).symm⟩
  rintro ⟨i,b,rfl⟩
  exact ⟨i,(⟨i.is_lt⟩,b),image_closed i b⟩
theorem permutes (n : ℕ) : CW.PermutesCells (antipode n) := by
  intro S h
  obtain ⟨i,b,rfl⟩ := (caps S).mp h
  refine (caps _).mpr ⟨i,!b,?_⟩
  ext x; change x ∈ cap i (!b) ↔ -x ∈ cap i b
  cases b <;> simp [cap,flip,hi]

theorem subcap (i j : Fin (n+1)) (h : i < j) (b c : Bool) : cap i b ⊆ cap j c := by
  intro x hx
  refine ⟨?_,fun k hk => hx.2 _ (h.trans hk)⟩
  have he : x.val j = 0 := hx.2 j h
  cases c <;> simp [flip,he]

def pole (i : Fin (n+1)) (b : Bool) : Sphere n := flip b ⟨EuclideanSpace.single i 1,by simp⟩
theorem pole_mem (i : Fin (n+1)) (b : Bool) : pole i b ∈ cap i b := by
  refine ⟨by simp [pole],(hi_flip _ _ _).mpr ?_⟩
  intro j hj; simp [hj.ne']
theorem pole_top (b : Bool) (i : Fin (n+1)) (c : Bool)
    (h : pole (Fin.last n) b ∈ cap i c) : i = Fin.last n ∧ b = c := by
  have eq : i = Fin.last n := by
    by_contra hn
    have hh := h.2 _ (lt_of_le_of_ne (Fin.le_last _) hn)
    cases b <;> simp [pole,flip] at hh
  subst i
  have hh := h.1
  refine ⟨rfl,?_⟩
  cases b <;> cases c <;> norm_num [pole,flip] at *

def facet (n : ℕ) (b : Bool) : CW.Facet (Sphere n) := by
  refine ⟨cap (Fin.last n) b,(caps _).mpr ⟨_,_,rfl⟩,?_⟩
  intro S hS h
  obtain ⟨j,c,rfl⟩ := (caps S).mp hS
  obtain ⟨rfl,rfl⟩ := pole_top b j c (h (pole_mem _ _))
  exact Subset.rfl

theorem facet_count (n : ℕ) : Nat.card (CW.Facet (Sphere n)) = 2 := by
  have h : Function.Bijective (facet n) := by
    constructor
    · intro b c he
      have eq : cap (Fin.last n) b = cap (Fin.last n) c := congrArg Subtype.val he
      exact (pole_top b _ c (eq ▸ pole_mem _ b)).2
    rintro ⟨S,hS⟩
    obtain ⟨i,b,rfl⟩ := (caps S).mp hS.1
    have sub : cap i b ⊆ cap (Fin.last n) b := by
      rcases (Fin.le_last i).eq_or_lt with rfl|hh
      · rfl
      exact subcap _ _ hh _ _
    exact ⟨b,Subtype.ext (Subset.antisymm (hS.2 (facet n b).property.1 sub) sub)⟩
  rw [← Nat.card_congr (Equiv.ofBijective (facet n) h)]; simp

theorem count (m : ℕ) (hm : m ≤ n) : Nat.card (CW.Cell (Sphere n) m) = 2 := by
  change Nat.card (PLift (m < n+1) × Bool) = 2
  have : Unique (PLift (m < n+1)) := ⟨⟨⟨by omega⟩⟩,fun _ => rfl⟩
  rw [Nat.card_prod,Nat.card_unique]; simp

theorem not_strong (n : ℕ) (hn : 0 < n) : ¬CW.StrongRegular (Sphere n) := by
  intro h
  let x := pole (0 : Fin (n+1)) false
  have hh (b) : pole (0 : Fin (n+1)) b ∈ cap (Fin.last n) false := subcap _ _ hn _ _ (pole_mem _ b)
  exact h.no_pair (τ := antipode n) (fun y => neg_neg y) (projectiveDoubleCover n).free (permutes n)
    (facet n false).property.1 (hh false) (hh true)

/-- Remark 13. The usual hemispherical cells are regular in every dimension. -/
theorem regular_example (n : ℕ) :
    letI := cw n
    RelCWComplex.Finite (univ : Set (Sphere n)) ∧
    (∀ m (i : CW.Cell (Sphere n) m), IsEmbedding (CW.characteristic i)) ∧
    CW.PermutesCells (antipode n) ∧ (∀ m ≤ n, Nat.card (CW.Cell (Sphere n) m) = 2) ∧
    Nat.card (CW.Vertex (Sphere n)) = 2 ∧ Nat.card (CW.Facet (Sphere n)) = 2 ∧
    index (antipode n) = ↑(n : ℝ) ∧ (0 < n → ¬CW.StrongRegular (Sphere n)) :=
  ⟨finite n,embedded,permutes n,count,count 0 (Nat.zero_le _),facet_count n,index_sphere n,not_strong n⟩
end TopologicalFLM.Hemispheres
