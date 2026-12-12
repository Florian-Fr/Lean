module

public import TopComb.Index.FlagComplex
public import TopComb.Index.Signed
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# The complexes `Z(G)` and `Z̃(G)`

For a finite simple graph `G` on `V`:

* `Sep G A B`: `A` and `B` are disjoint and no vertex of `A` is adjacent to a vertex of `B`;
* `sepJoin G X`: the separated deleted join `X^{*2}_{Δ̄}` of a family `X` of faces (containing
  `∅`), with plus vertices `Sum.inl v` and minus vertices `Sum.inr v`;
* `cliques G`: the faces of the flag complex `Ḡ` (including `∅`);
* `sepData G`: the graph of `Z̃(G) = Ḡ^{*2}_{Δ̄}` with the involution exchanging `v⁺` and `v⁻`, as
  a `TopComb.FlagComplex.Data`; `faces_sepData` identifies its flag complex with
  `sepJoin G (cliques G)`;
* `Ztilde G ⊂ ℝ^{V ⊕ V}`: the realization of `Z̃(G)`, with its involution `iota G`;
* `Zfaces G`: the faces of `Z(G)` (all sets of at most two vertices, and the sets of at least three
  vertices whose triangles span an odd number of edges of `G`), and `Zpoints G ⊂ ℝ^V`, its
  realization;
* `quotFaces G`: the faces of the quotient complex `Z̃(G)/(ℤ/2)`, the images of the faces of
  `Z̃(G)` under `v^± ↦ v`.

Realizations are the paper's: a point of `|K|` is a probability vector whose support is a face.
-/

noncomputable section
open Finset TopComb

namespace RandomInvolution

variable {V : Type} (G : SimpleGraph V)

/-- `A` and `B` are disjoint, and no vertex of `A` is adjacent in `G` to a vertex of `B`. -/
def Sep (A B : Finset V) : Prop := Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- The cliques of `G`, including `∅`: the faces of the flag complex `Ḡ`. -/
def cliques : Set (Finset V) := {σ | G.IsClique (σ : Set V)}

/-- The separated deleted join `X^{*2}_{Δ̄}` of a family `X` of faces on `V` (which contains
`∅`), separated with respect to `G`: the sets `σ ⊔ τ`, with `σ` on the plus vertices `Sum.inl v`
and `τ` on the minus vertices `Sum.inr v`, such that `σ, τ ∈ X` and `Sep G σ τ`. -/
def sepJoin (X : Set (Finset V)) : Set (Finset (Signed.Label V)) :=
  {ω | ω.toLeft ∈ X ∧ ω.toRight ∈ X ∧ Sep G ω.toLeft ω.toRight}

/-- The adjacency of `Z̃(G)`: two vertices of one sign are joined iff they are equal or adjacent
in `G`; `v⁺` and `w⁻` are joined iff `v ≠ w` and `v`, `w` are not adjacent in `G`. -/
def sepRel : Signed.Label V → Signed.Label V → Prop
  | .inl a, .inl b => a = b ∨ G.Adj a b
  | .inr a, .inr b => a = b ∨ G.Adj a b
  | .inl a, .inr b => a ≠ b ∧ ¬ G.Adj a b
  | .inr a, .inl b => a ≠ b ∧ ¬ G.Adj a b

/-- The graph of `Z̃(G) = Ḡ^{*2}_{Δ̄}` with the involution `v⁺ ↔ v⁻`. -/
def sepData : FlagComplex.Data (Signed.Label V) where
  R := sepRel G
  s := Signed.flip V
  ss := Signed.twice
  symm := by
    rintro (a|a) (b|b) h <;> simp only [sepRel] at h ⊢
    · exact h.imp Eq.symm fun h => G.adj_symm h
    · exact ⟨h.1.symm, fun h' => h.2 (G.adj_symm h')⟩
    · exact ⟨h.1.symm, fun h' => h.2 (G.adj_symm h')⟩
    · exact h.imp Eq.symm fun h => G.adj_symm h
  swap := by rintro (a|a) (b|b) <;> rfl
  noPair := by rintro (a|a) <;> simp [sepRel]

theorem sepData_refl : FlagComplex.Refl (sepData G) := by
  rintro (a|a) <;> exact Or.inl rfl

/-- The vertex sets of `Z̃(G)` whose vertices are pairwise joined are exactly the members of the
separated deleted join of `Ḡ`. -/
theorem pairwise_sepRel_iff (ω : Finset (Signed.Label V)) :
    (∀ i ∈ ω, ∀ j ∈ ω, sepRel G i j) ↔ ω ∈ sepJoin G (cliques G) := by
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, ?_, fun a ha b hb => ?_⟩
    · exact (h _ (mem_toLeft.mp ha) _ (mem_toLeft.mp hb)).resolve_left hab
    · exact (h _ (mem_toRight.mp ha) _ (mem_toRight.mp hb)).resolve_left hab
    · exact Finset.disjoint_left.mpr fun a ha hb =>
        (h _ (mem_toLeft.mp ha) _ (mem_toRight.mp hb)).1 rfl
    · exact (h _ (mem_toLeft.mp ha) _ (mem_toRight.mp hb)).2
  · rintro ⟨h₁, h₂, hd, hn⟩ (a|a) ha (b|b) hb
    · by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr (h₁ (mem_toLeft.mpr ha) (mem_toLeft.mpr hb) hab)
    · exact ⟨fun e => Finset.disjoint_left.mp hd (mem_toLeft.mpr ha) (e ▸ mem_toRight.mpr hb),
        hn a (mem_toLeft.mpr ha) b (mem_toRight.mpr hb)⟩
    · exact ⟨fun e => Finset.disjoint_left.mp hd (mem_toLeft.mpr hb) (e ▸ mem_toRight.mpr ha),
        fun h => hn b (mem_toLeft.mpr hb) a (mem_toRight.mpr ha) (G.adj_symm h)⟩
    · by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr (h₂ (mem_toRight.mpr ha) (mem_toRight.mpr hb) hab)

/-- §2 of arXiv:2210.11316: the flag complex of `sepData G` is `Z̃(G) = Ḡ^{*2}_{Δ̄}`. -/
theorem faces_sepData : (FlagComplex.complex (sepData G) (sepData_refl G)).faces =
    {ω | ω.Nonempty ∧ ω ∈ sepJoin G (cliques G)} := by
  ext ω
  exact and_congr Iff.rfl (pairwise_sepRel_iff G ω)

variable [Fintype V]

/-- The realization `|Z̃(G)| ⊂ ℝ^{V ⊕ V}`. -/
abbrev Ztilde : Set (Signed.Label V → ℝ) := FlagComplex.points (sepData G)

/-- The free involution `ι` of `|Z̃(G)|`, exchanging the coordinates of `v⁺` and `v⁻`. -/
def iota : C(Ztilde G, Ztilde G) :=
  ⟨FlagComplex.flip (sepData G), continuous_induced_rng.mpr
    (continuous_pi fun i => (continuous_apply ((sepData G).s i)).comp continuous_subtype_val)⟩

theorem iota_inl (x : Ztilde G) (v : V) : (iota G x).val (.inl v) = x.val (.inr v) := rfl

theorem iota_inr (x : Ztilde G) (v : V) : (iota G x).val (.inr v) = x.val (.inl v) := rfl

theorem iota_involutive : Function.Involutive (iota G) := fun x =>
  Subtype.ext (funext fun i => by cases i <;> rfl)

variable [DecidableEq V]

/-- The faces of the quotient complex `Z̃(G)/(ℤ/2)`: the images of the faces of `Z̃(G)` under
`v^± ↦ v`. -/
def quotFaces : Set (Finset V) :=
  {τ | ∃ ω ∈ (FlagComplex.complex (sepData G) (sepData_refl G)).faces,
    ω.image Signed.base = τ}

variable [DecidableRel G.Adj]

/-- The number of edges of `G` among three vertices `a`, `b`, `c`. -/
def triangleEdges (a b c : V) : ℕ :=
  (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0)

/-- The faces of `Z(G)`: nonempty sets all of whose triangles span an odd number of edges of `G`.
Every set of at most two vertices is a face. -/
def Zfaces : Set (Finset V) :=
  {τ | τ.Nonempty ∧ ∀ a ∈ τ, ∀ b ∈ τ, ∀ c ∈ τ, a ≠ b → a ≠ c → b ≠ c →
    Odd (triangleEdges G a b c)}

/-- The realization `|Z(G)| ⊂ ℝ^V`: probability vectors whose support is a face of `Z(G)`. -/
def Zpoints : Set (V → ℝ) :=
  {y | y ∈ simplex V ∧ univ.filter (fun v => y v ≠ 0) ∈ Zfaces G}

end RandomInvolution
