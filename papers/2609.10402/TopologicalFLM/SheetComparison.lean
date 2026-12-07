module

public import TopologicalFLM.AlgorithmTheorem

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets

open CategoryTheory MonoidalCategory
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)
variable (w : Height.H (QuotientSpace t) 1)
abbrev Cochain (V : Type) := List V → Bool
def edge (s : V → V) : Cochain V
  | x::y::_ => xor (decide (x < s x)) (decide (y < s y))
  | _ => true
def aw (f g : Cochain V) (l : List V) := f (l.take 2) && g (l.drop 1)
def boundary (f : Finset V → Bool) (a : Finset V) := ((a.sort (· ≤ ·)).map fun v => f (a.erase v)).foldl xor false
def Invariant (f : Finset V → Bool) := ∀ a,f (a.image t.s) = f a
def Coboundary (d : ℕ) (c : Cochain V) := ∃ f,Invariant t f ∧
  ∀ a ∈ K,a.card=d+1 → boundary f a = c (ordered t.s a)
def heightCup {X : Type} [TopologicalSpace X] (d : ℕ) (x : Height.H X 1) (y : Height.H X d) : ↥(Height.H X (d+1)) :=
  (TopCat.of X).singularCup Height.F (λ_ Height.R).inv (λ_ Height.R).hom 1 d (d+1) (by omega) x y
/-- Standard cochain facts for the orbit Δ-complex ordered by vertex orbits.
The comparison is allowed to be any relation between representing cocycles
and singular classes. It identifies w with the edge cocycle. -/
structure ComparisonInput where
  Rep : (d : ℕ) → Height.H (QuotientSpace t) d → Cochain V → Prop
  sheet : Rep 1 w (edge t.s)
  congr : ∀ d x f g,Rep d x f → (∀ l,l.length=d+1 → f l=g l) → Rep d x g
  cup : ∀ d (x : Height.H (QuotientSpace t) 1) (y : Height.H (QuotientSpace t) d) f g,
    Rep 1 x f → Rep d y g → Rep (d+1) (heightCup (X := QuotientSpace t) d x y) (aw f g)
  zero : ∀ d,0 < d → ∀ x f,Rep d x f → (x=0 ↔ Coboundary t d f)

theorem changes_rep (c : ComparisonInput t w) (n : ℕ) :
    c.Rep (n+1) (Height.power w n) (changes t.s) := by
  induction n with
  | zero =>
    apply c.congr _ _ _ _ c.sheet
    rintro (_|⟨x,_|⟨y,_|⟨z,r⟩⟩⟩) h <;> simp_all [edge,changes]
  | succ n ih =>
    apply c.congr _ _ _ _ (c.cup _ _ _ _ _ c.sheet ih)
    intro l _
    rcases l with _|⟨x,_|⟨y,r⟩⟩ <;> simp [aw,edge,changes]

theorem factors_key (f : Finset V → Bool) (h : Invariant t f) :
    ∃ g : Key V → Bool,∀ a,g (key t.s a)=f a := by
  classical
  let g := fun S => if e : ∃ a,key t.s a=S then f e.choose else false
  refine ⟨g,fun a => ?_⟩
  have e : ∃ b,key t.s b=key t.s a := ⟨a,rfl⟩
  unfold g;rw [dite_eq_left e]
  rcases (key_eq _ t.ss).mp e.choose_spec with eq|eq
  · rw [eq]
  rw [eq,h]

theorem comparison (c : ComparisonInput t w) : FormulaInput t w := by
  intro n
  rw [c.zero _ (by omega) _ _ (changes_rep t w c n)]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨g,hg⟩ := factors_key t f hf
    exact ⟨g,fun a ha hsize => by simpa [Satisfies,equation,List.map_map,Function.comp_def,hg,boundary] using h _ ha hsize⟩
  rintro ⟨g,hg⟩
  refine ⟨fun a => g (key t.s a),fun a => ?_,fun a ha h => ?_⟩
  · exact congrArg g ((key_eq _ t.ss).mpr (.inr rfl))
  simpa [Satisfies,equation,List.map_map,Function.comp_def,boundary] using hg _ ha h

theorem height_algorithm [Fintype V] (c : ComparisonInput t w) (ind : IndexInput t w)
    (test : Solver V) (elim : EliminationInput test) (fs : Facets V) (hp : Presents K fs) (L)
    (hn : 2 ≤ Fintype.card V) (hl : Fintype.card V ≤ L) (hf : Fits fs L) :
    Maximum (PowerNonzero t w) (compute t.s test fs L) ∧
    ∀ k,(heightWork t.s fs L k:ℝ) ≤ Real.exp ((296*(4*k+2))*Real.log (L:ℝ)^3) :=
  height_quasipolynomial t w (comparison t w c) ind test elim fs hp L hn hl hf
end TopologicalFLM.Algorithms.Sheets
