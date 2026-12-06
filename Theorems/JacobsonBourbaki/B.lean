import Mathlib

/-!
# Jacobson–Bourbaki theorem, statement B (Gauss, blind formalizer)

Source (issue TuriMath/jacobson-bourbaki-theorem#1, quoting L. Kadison, arXiv:0706.1215, §6):
> The Jacobson-Bourbaki correspondence is usually given between subfields F of finite codimension
> in a field E on the one hand, and their linear endomorphism rings End E_F on the other hand.
> A subring of End E_F which is itself an endomorphism ring of this form is characterized by
> containing λ(E) and being finite dimensional over this. The inverse correspondence associates to
> such a subring R ⊆ End E_F, the subfield End _R E, since _R E is simple as a module. (The
> centralizer or commutant of R in End E_Z in other words.) The correspondences are inverse to one
> another by the Jacobson-Chevalley density theorem […]

Elementary phrasing: subfields and subrings are plain sets with their closure properties written
out; "finite codimension" and "finite dimensional over λ(E)" are written as "there is a finite
spanning family"; `End E_F` and the commutant are written as explicit sets of maps / elements.
No `Subfield`, `Subring`, `Module`, `FiniteDimensional` or `finrank` is used.

Line-by-line mapping, source → Lean:
* "a field E"                                ↦ `(E : Type u) [Field E]` (any characteristic, any size)
* "End E_ℤ" (additive endomorphisms of E)    ↦ `E →+ E`; multiplication in this ring is `f.comp g`
* "λ(a)" (multiplication by a ∈ E)           ↦ `AddMonoidHom.mulLeft a`, i.e. `x ↦ a * x`
* "subfields F … in E"                       ↦ `F : Set E` with `IsSubfieldSet F`
                                                (0, 1, `+`, `-`, `*`, inverses of nonzero elements)
* "of finite codimension"                    ↦ `FinCodim F`: finitely many `b i : E` such that every
                                                `x` is `∑ c i * b i` with all `c i ∈ F` ([E:F] < ∞)
* "End E_F" (F-linear endomorphisms)         ↦ `EndOver F = {f : E →+ E | ∀ c ∈ F, ∀ x, f (c*x) = c * f x}`
* "a subring of End E_ℤ"                     ↦ `R : Set (E →+ E)` with `IsSubringEnd R`
                                                (0, identity, `+`, `-`, composition)
* "containing λ(E)"                          ↦ `∀ a : E, AddMonoidHom.mulLeft a ∈ R`
* "finite dimensional over this [λ(E)]"      ↦ `FinDimOverE R`: finitely many `g i ∈ R` such that every
                                                `r ∈ R` is `x ↦ ∑ c i * g i x` (= ∑ λ(c i) ∘ g i), `c i ∈ E`
* "End _R E … the commutant of R"            ↦ `FixedBy R = {a : E | ∀ r ∈ R, ∀ x, r (a*x) = a * r x}`
                                                (the a with λ(a) ∘ r = r ∘ λ(a) for all r ∈ R)
* "the subfield End _R E"                    ↦ `IsSubfieldSet (FixedBy R)` and `FinCodim (FixedBy R)`
* F ↦ End E_F lands on the right side        ↦ part 1: `EndOver F` is a subring, contains λ(E),
                                                is finite dimensional over λ(E)
* "inverse to one another"                   ↦ part 1: `FixedBy (EndOver F) = F`;
                                                part 2: `EndOver (FixedBy R) = R`

The dimension count [E:F] = dim_E End E_F is not part of the statement (issue notes), nor is the
division-ring extension.
-/

universe u

namespace TuriMath.JacobsonBourbaki.B

section Defs

variable {E : Type u} [Field E]

/-- `F` is a subfield of `E`: contains `0`, `1`, closed under `+`, `-`, `*` and inverses of
nonzero elements. -/
def IsSubfieldSet (F : Set E) : Prop :=
  (0 : E) ∈ F ∧ (1 : E) ∈ F ∧ (∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) ∧ (∀ a ∈ F, -a ∈ F) ∧
    (∀ a ∈ F, ∀ b ∈ F, a * b ∈ F) ∧ (∀ a ∈ F, a ≠ 0 → a⁻¹ ∈ F)

/-- `E` is finite dimensional over `F`: a finite family `b` spans `E` with coefficients in `F`. -/
def FinCodim (F : Set E) : Prop :=
  ∃ (n : ℕ) (b : Fin n → E), ∀ x : E, ∃ c : Fin n → E, (∀ i, c i ∈ F) ∧ x = ∑ i, c i * b i

/-- `R` is a subring of the ring of additive endomorphisms of `E` (product = composition). -/
def IsSubringEnd (R : Set (E →+ E)) : Prop :=
  (0 : E →+ E) ∈ R ∧ AddMonoidHom.id E ∈ R ∧ (∀ f ∈ R, ∀ g ∈ R, f + g ∈ R) ∧
    (∀ f ∈ R, -f ∈ R) ∧ (∀ f ∈ R, ∀ g ∈ R, f.comp g ∈ R)

/-- `R` is finite dimensional as a left `E`-vector space, where `a • r = λ(a) ∘ r`:
finitely many `g i ∈ R` such that every `r ∈ R` is `x ↦ ∑ c i * g i x` for some `c i ∈ E`. -/
def FinDimOverE (R : Set (E →+ E)) : Prop :=
  ∃ (n : ℕ) (g : Fin n → (E →+ E)), (∀ i, g i ∈ R) ∧
    ∀ r ∈ R, ∃ c : Fin n → E, ∀ x : E, r x = ∑ i, c i * g i x

/-- `End E_F`: additive endomorphisms of `E` that are `F`-linear. -/
def EndOver (F : Set E) : Set (E →+ E) :=
  {f | ∀ c ∈ F, ∀ x : E, f (c * x) = c * f x}

/-- The commutant of `R` inside `λ(E)`: elements `a` with `λ(a) ∘ r = r ∘ λ(a)` for all `r ∈ R`. -/
def FixedBy (R : Set (E →+ E)) : Set E :=
  {a | ∀ r ∈ R, ∀ x : E, r (a * x) = a * r x}

end Defs

/-- The Jacobson–Bourbaki correspondence for fields: `F ↦ End E_F` and `R ↦ FixedBy R` map
finite-codimension subfields and finite-dimensional subrings containing `λ(E)` to each other,
and are mutually inverse. -/
def Statement : Prop :=
  ∀ (E : Type u) [Field E],
    (∀ F : Set E, IsSubfieldSet F → FinCodim F →
      IsSubringEnd (EndOver F) ∧ (∀ a : E, AddMonoidHom.mulLeft a ∈ EndOver F) ∧
        FinDimOverE (EndOver F) ∧ FixedBy (EndOver F) = F) ∧
    (∀ R : Set (E →+ E), IsSubringEnd R → (∀ a : E, AddMonoidHom.mulLeft a ∈ R) →
      FinDimOverE R →
        IsSubfieldSet (FixedBy R) ∧ FinCodim (FixedBy R) ∧ EndOver (FixedBy R) = R)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- Part 1, trivial case: in any field, `F = E` is a subfield of finite codimension (basis `{1}`). -/
example (K : Type u) [Field K] : IsSubfieldSet (Set.univ : Set K) ∧ FinCodim (Set.univ : Set K) := by
  refine ⟨by simp [IsSubfieldSet], 1, fun _ => 1, fun x => ⟨fun _ => x, by simp, by simp⟩⟩

/-- Part 1, a real case: `ℝ` inside `ℂ` is a subfield of codimension 2 (basis `1, i`). -/
example : IsSubfieldSet (Set.range ((↑) : ℝ → ℂ)) ∧ FinCodim (Set.range ((↑) : ℝ → ℂ)) := by
  refine ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_, ?_⟩, 2, ![1, Complex.I], fun x => ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, by push_cast; ring⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨-a, by push_cast; ring⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, by push_cast; ring⟩
  · rintro _ ⟨a, rfl⟩ _; exact ⟨a⁻¹, by push_cast; ring⟩
  · refine ⟨![(x.re : ℂ), (x.im : ℂ)], ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨x.re, rfl⟩
      · exact ⟨x.im, rfl⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      exact (Complex.re_add_im x).symm

/-- Part 2: in any field, `R = λ(E)` is a subring containing `λ(E)`, of dimension 1 over `λ(E)`. -/
example (K : Type u) [Field K] :
    let R : Set (K →+ K) := Set.range AddMonoidHom.mulLeft
    IsSubringEnd R ∧ (∀ a : K, AddMonoidHom.mulLeft a ∈ R) ∧ FinDimOverE R := by
  intro R
  refine ⟨⟨⟨0, by ext; simp⟩, ⟨1, by ext; simp⟩, ?_, ?_, ?_⟩, fun a => ⟨a, rfl⟩,
    1, fun _ => AddMonoidHom.id K, fun _ => ⟨1, by ext; simp⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, by ext; simp [add_mul]⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨-a, by ext; simp⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, by ext; simp [mul_assoc]⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨fun _ => a, fun x => by simp⟩

/-! ## Concrete checks

* Complex conjugation is `ℝ`-linear, so it lies in `End ℂ_ℝ`: conj(2·(1+i)) = 2 − 2i = 2·conj(1+i).
* It is not `ℂ`-linear: for c = i, x = 1, conj(i·1) = −i but i·conj(1) = i. So conjugation is not in
  `End ℂ_ℂ = λ(ℂ)`, and `i` is not in `FixedBy (End ℂ_ℝ)` — consistent with `FixedBy (End ℂ_ℝ) = ℝ`.
* Every `λ(a)` commutes with every `λ(b)`: a·(b·x) = b·(a·x), e.g. 2·(3·5) = 30 = 3·(2·5). -/

/-- Complex conjugation as an additive endomorphism of `ℂ`. -/
noncomputable abbrev conjHom : ℂ →+ ℂ := (starRingEnd ℂ).toAddMonoidHom

example : conjHom ∈ EndOver (Set.range ((↑) : ℝ → ℂ)) := by
  rintro _ ⟨a, rfl⟩ x
  simp [conjHom, map_mul, Complex.conj_ofReal]

example : conjHom ∉ EndOver (Set.univ : Set ℂ) := by
  intro h
  have := h Complex.I trivial 1
  simp [conjHom, Complex.ext_iff] at this
  norm_num at this

example : Complex.I ∉ FixedBy (EndOver (Set.range ((↑) : ℝ → ℂ))) := by
  intro h
  have hc : conjHom ∈ EndOver (Set.range ((↑) : ℝ → ℂ)) := by
    rintro _ ⟨a, rfl⟩ x
    simp [conjHom, map_mul, Complex.conj_ofReal]
  have := h conjHom hc 1
  simp [conjHom, Complex.ext_iff] at this
  norm_num at this

example : (2 : ℚ) * (3 * 5) = 3 * (2 * 5) := by norm_num

end TuriMath.JacobsonBourbaki.B
