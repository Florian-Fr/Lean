module

public import TopComb.RelativePersistence.Quotient

/-!
# Filtered pairs of chain spaces

A finite based chain space can be given by its square-zero differential and two cell birth
functions. The times take values in `WithTop τ`. The extra time `⊤` adds every cell to both
complexes, and the persistence module uses the original times in `τ`. A construction from
the cell sets at finitely many levels gives the same subspaces.
-/

@[expose] public section

noncomputable section

open Finsupp Set Submodule
open scoped Classical

namespace TopComb.RelativePersistence

variable {ι τ K : Type*} [LinearOrder τ] [Field K]

/-- An enumeration respecting a function. The positions need only preserve the order. -/
structure Enumeration (f : ι → τ) where
  /-- Positions of the labels. -/
  pos : ι → ℕ
  inj : Function.Injective pos
  ordered {i j : ι} : pos i ≤ pos j → f i ≤ f j

theorem Enumeration.initial {f : ι → τ} (e : Enumeration f) (t : τ) :
    IsInitial e.pos {i | f i ≤ t} :=
  fun _ hi _ hj ↦ (e.ordered hj).trans hi

/-- Every function on a finite set can be sorted, with ties broken by a secondary key. -/
theorem exists_enumeration [Finite ι] (f g : ι → τ) :
    ∃ e : Enumeration f, ∀ i j, f i = f j → e.pos i ≤ e.pos j → g i ≤ g j := by
  obtain ⟨n, ⟨r⟩⟩ := Finite.exists_equiv_fin ι
  let key := fun i ↦ toLex (f i, toLex (g i, r i))
  let pos := fun i ↦ {a | key a < key i}.ncard
  have hlt {i j : ι} (h : key i < key j) : pos i < pos j := by
    refine Set.ncard_lt_ncard ?_ (toFinite _)
    exact ⟨fun _ ha ↦ lt_trans ha h, fun hc ↦ lt_irrefl (key i) (hc h)⟩
  have hle {i j : ι} (h : pos i ≤ pos j) : key i ≤ key j :=
    le_of_not_gt fun h' ↦ h.not_gt (hlt h')
  have hinj : Function.Injective pos := by
    intro i j h
    have he := le_antisymm (hle h.le) (hle h.ge)
    exact r.injective (congrArg (fun x ↦ (ofLex (ofLex x).2).2) he)
  have hord {i j : ι} (h : pos i ≤ pos j) : f i ≤ f j := by
    rcases Prod.Lex.le_iff.mp (hle h) with h' | ⟨h', _⟩
    exacts [h'.le, h'.le]
  refine ⟨⟨pos, hinj, hord⟩, fun i j he h ↦ ?_⟩
  rcases Prod.Lex.le_iff.mp (hle h) with h' | ⟨_, h'⟩
  · exact (h'.ne he).elim
  rcases Prod.Lex.le_iff.mp h' with h'' | ⟨h'', _⟩
  exacts [h''.le, h''.le]

/-- An enumeration in increasing order, with ties arbitrary. -/
def enumerate [Finite ι] (f : ι → τ) : Enumeration f := (exists_enumeration f f).choose

/-- The chains supported on cells present by `t`. -/
def chains (K : Type*) [Field K] (f : ι → WithTop τ) (t : WithTop τ) :
    Submodule K (ι →₀ K) := supported K K {i | f i ≤ t}

theorem chains_mono (f : ι → WithTop τ) : Monotone (chains K f) :=
  fun _ _ h ↦ supported_mono fun _ hi ↦ le_trans hi h

theorem chains_top (f : ι → WithTop τ) : chains K f ⊤ = ⊤ := by
  simp [chains]

/-- Algebraic input to Algorithm 1 of arXiv:2602.03163. The differential acts on the total
chain space. The two birth functions specify nested subcomplexes at every original time. -/
structure Pair (K ι τ : Type*) [Field K] [LinearOrder τ] where
  /-- The total differential. -/
  D : (ι →₀ K) →ₗ[K] (ι →₀ K)
  square (x : ι →₀ K) : D (D x) = 0
  /-- Births of the cells in the ambient complex. -/
  F : ι → WithTop τ
  /-- Births of the cells in the subcomplex. -/
  G : ι → WithTop τ
  nested (i : ι) : F i ≤ G i
  mapF (t : τ) : (chains K F t).map D ≤ chains K F t
  mapG (t : τ) : (chains K G t).map D ≤ chains K G t

namespace Pair

variable (X : Pair K ι τ)

/-- Relative cycles, Definition 4 of arXiv:2602.03163. -/
def cycles (t : WithTop τ) : Submodule K (ι →₀ K) :=
  chains K X.F t ⊓ (chains K X.G t).comap X.D

/-- Relative boundaries, Definition 4 of arXiv:2602.03163. -/
def boundaries (t : WithTop τ) : Submodule K (ι →₀ K) :=
  chains K X.G t ⊔ (chains K X.F t).map X.D

theorem cycles_top : X.cycles ⊤ = ⊤ := by
  simp [cycles, chains_top]

theorem boundaries_top : X.boundaries ⊤ = ⊤ := by
  simp [boundaries, chains_top]

theorem cycles_mono : Monotone X.cycles :=
  fun _ _ h ↦ inf_le_inf (chains_mono X.F h) (comap_mono (chains_mono X.G h))

theorem boundaries_mono : Monotone X.boundaries :=
  fun _ _ h ↦ sup_le_sup (chains_mono X.G h) (map_mono (chains_mono X.F h))

theorem boundaries_le_cycles (t : WithTop τ) : X.boundaries t ≤ X.cycles t := by
  induction t using WithTop.recTopCoe with
  | top => rw [X.cycles_top]; exact le_top
  | coe t =>
    refine sup_le (le_inf ?_ (map_le_iff_le_comap.mp (X.mapG t))) (le_inf (X.mapF t) ?_)
    · exact supported_mono fun i hi ↦ (X.nested i).trans hi
    · rintro _ ⟨x, _, rfl⟩
      rw [mem_comap, X.square]
      exact zero_mem _

/-- The pair of filtrations whose quotient is persistent relative homology, Equation (1)
and Definition 4 of arXiv:2602.03163. -/
def quotient : FilteredQuotient K (ι →₀ K) τ where
  Z t := X.cycles t
  B t := X.boundaries t
  monoZ := fun _ _ h ↦ X.cycles_mono (WithTop.coe_le_coe.mpr h)
  monoB := fun _ _ h ↦ X.boundaries_mono (WithTop.coe_le_coe.mpr h)
  le t := X.boundaries_le_cycles t

end Pair

section FiniteLevels

variable [Finite τ]

/-- The first time a cell is present, or the extension time if it never appears. -/
def entry (F : τ → Set ι) (i : ι) : WithTop τ :=
  if h : {t | i ∈ F t}.Nonempty then
    ↑(({t | i ∈ F t}.exists_min_image id (toFinite _) h).choose)
  else ⊤

theorem entry_le_iff {F : τ → Set ι} (hF : Monotone F) (i : ι) (t : τ) :
    entry F i ≤ t ↔ i ∈ F t := by
  unfold entry
  split
  next h =>
    rw [WithTop.coe_le_coe]
    obtain ⟨ha, hmin⟩ := ({t | i ∈ F t}.exists_min_image id (toFinite _) h).choose_spec
    exact ⟨fun h ↦ hF h ha, fun ht ↦ hmin t ht⟩
  next h =>
    exact iff_of_false (WithTop.coe_lt_top t).not_ge fun ht ↦ h ⟨t, ht⟩

theorem chains_entry {F : τ → Set ι} (hF : Monotone F) (t : τ) :
    chains K (entry F) t = supported K K (F t) := by
  simp [chains, entry_le_iff hF]

/-- Build the input directly from any two nested filtrations of cell sets on finitely many
levels. No cell is required to enter the subcomplex. -/
def Pair.ofFiltrations (D : (ι →₀ K) →ₗ[K] (ι →₀ K)) (hD : ∀ x, D (D x) = 0)
    (F G : τ → Set ι) (hF : Monotone F) (hG : Monotone G) (hGF : ∀ t, G t ⊆ F t)
    (dF : ∀ t, (supported K K (F t)).map D ≤ supported K K (F t))
    (dG : ∀ t, (supported K K (G t)).map D ≤ supported K K (G t)) :
    Pair K ι τ where
  D := D
  square := hD
  F := entry F
  G := entry G
  nested i := by
    by_cases h : entry G i = ⊤
    · rw [h]
      exact le_top
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← ht, entry_le_iff hF]
    exact hGF t ((entry_le_iff hG i t).mp ht.ge)
  mapF t := by rw [chains_entry hF]; exact dF t
  mapG t := by rw [chains_entry hG]; exact dG t

end FiniteLevels

end TopComb.RelativePersistence
