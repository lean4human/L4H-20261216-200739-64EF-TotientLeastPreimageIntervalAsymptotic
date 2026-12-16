import Mathlib

/-
The scale and arithmetic coefficient definitions below reuse E416's explicit
asymptotic target, adapted from OpenAI's ComparatorChallenges/TotientAsymptotic.lean
at adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache-2.0.
The strict value cutoff is from Erdős (1979), printed p. 80.
-/

open Filter
open scoped BigOperators Topology Classical

def Erdos416Explicit.IsTotient (v : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ n.totient = v

noncomputable def Erdos416Explicit.V (x : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter Erdos416Explicit.IsTotient).card : ℝ)

noncomputable def Erdos416Explicit.ell (v : ℕ) : ℕ :=
  if h : Erdos416Explicit.IsTotient v then Nat.find h else 0

noncomputable def Erdos416Explicit.a (j : ℕ) : ℝ := (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1

def Erdos416Explicit.RenewalRootSet : Set ℝ :=
  {z | 0 < z ∧ z < 1 ∧ (∑' j : ℕ, Erdos416Explicit.a (j+1) * z^(j+1)) = 1}

noncomputable def Erdos416Explicit.rho : ℝ := sInf Erdos416Explicit.RenewalRootSet

noncomputable def Erdos416Explicit.lam : ℝ := Real.log (1 / Erdos416Explicit.rho)

noncomputable def Erdos416Explicit.gamma : ℝ := (∑' j : ℕ, (j+1 : ℝ) * Erdos416Explicit.a (j+1) * Erdos416Explicit.rho^(j+1))⁻¹

noncomputable def Erdos416Explicit.g : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ d ∈ Finset.range (n+1), Erdos416Explicit.a (d+1) * Erdos416Explicit.g (n-d)
termination_by n => n

noncomputable def Erdos416Explicit.B (x : ℝ) : ℝ := Real.log (Real.log x)
noncomputable def Erdos416Explicit.psi (b : ℝ) : ℝ := (Real.log b - Real.log (Real.log b)) / Erdos416Explicit.lam

noncomputable def Erdos416Explicit.m (x : ℝ) : ℕ := ⌊Erdos416Explicit.psi (Erdos416Explicit.B x)⌋₊
noncomputable def Erdos416Explicit.theta (x : ℝ) : ℝ := Erdos416Explicit.psi (Erdos416Explicit.B x) - Erdos416Explicit.m x

noncomputable def Erdos416Explicit.G (x : ℝ) (j : ℕ) : ℝ :=
  (Erdos416Explicit.B x)^j / ((Nat.factorial j : ℝ) * ∏ i ∈ Finset.Icc 1 j, Erdos416Explicit.g i)

noncomputable def Erdos416Explicit.P (H : ℕ) : ℕ := ⌊Real.log (Real.log (H : ℝ))⌋₊
noncomputable def Erdos416Explicit.alpha (s : ℝ) : ℝ := Erdos416Explicit.lam * Real.exp (Erdos416Explicit.lam * s)

def Erdos416Explicit.largestPrimeFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

structure Erdos416Explicit.TailDatum (H : ℕ) where
  Q : Fin H → ℕ
  cofactor : ℕ

def Erdos416Explicit.tailPrime {H : ℕ} (η : Erdos416Explicit.TailDatum H) (h : ℕ) : ℕ :=
  if hH : h < H then η.Q ⟨h, hH⟩ else 1

noncomputable def Erdos416Explicit.tailLog {H : ℕ} (η : Erdos416Explicit.TailDatum H) (h : ℕ) : ℝ :=
  Real.log (Real.log (Erdos416Explicit.tailPrime η h : ℝ))

def Erdos416Explicit.IsWitness (H : ℕ) (s : ℝ) (η : Erdos416Explicit.TailDatum H) : Prop :=
  (∀ h : Fin H, h.val < Erdos416Explicit.P H → η.Q h = 1) ∧
  0 < η.cofactor ∧
  (∀ h ∈ Finset.Ico (Erdos416Explicit.P H) H, (Erdos416Explicit.tailPrime η h).Prime ∧
    (9 / 10 : ℝ) * Erdos416Explicit.alpha s * h * (Erdos416Explicit.rho^h)⁻¹ ≤ Erdos416Explicit.tailLog η h ∧
    Erdos416Explicit.tailLog η h ≤ (11 / 10 : ℝ) * Erdos416Explicit.alpha s * h * (Erdos416Explicit.rho^h)⁻¹ ∧
    (∑ l ∈ Finset.Ico (Erdos416Explicit.P H) h, Erdos416Explicit.a (h-l) * Erdos416Explicit.tailLog η l) ≤
      (1 + (1 / 10000 : ℝ) * Real.exp (-(h : ℝ) / 40)) * Erdos416Explicit.tailLog η h) ∧
  Erdos416Explicit.largestPrimeFactor η.cofactor ≤ Erdos416Explicit.tailPrime η (Erdos416Explicit.P H) ∧
  Real.log (η.cofactor : ℝ) ≤
    Real.exp (2 * Erdos416Explicit.alpha s * (Erdos416Explicit.P H : ℝ) * (Erdos416Explicit.rho^(Erdos416Explicit.P H))⁻¹)

noncomputable def Erdos416Explicit.w {H : ℕ} (η : Erdos416Explicit.TailDatum H) : ℕ :=
  η.cofactor * ∏ h ∈ Finset.Ico (Erdos416Explicit.P H) H, Erdos416Explicit.tailPrime η h

def Erdos416Explicit.witnesses (H : ℕ) (s : ℝ) (d : ℕ) :
    Set (Erdos416Explicit.TailDatum H) :=
  {η | Erdos416Explicit.IsWitness H s η ∧ (Erdos416Explicit.w η).totient = d}

noncomputable def Erdos416Explicit.D {H : ℕ} (h : ℕ) (η : Erdos416Explicit.TailDatum H) : ℝ :=
  ∑ l ∈ Finset.Ico (Erdos416Explicit.P H) H, Erdos416Explicit.a (h-l) * Erdos416Explicit.tailLog η l

noncomputable def Erdos416Explicit.maxD {H : ℕ} (h : ℕ) (T : Finset (Erdos416Explicit.TailDatum H)) : ℝ :=
  if ht : T.Nonempty then T.sup' ht (Erdos416Explicit.D h) else 0

noncomputable def Erdos416Explicit.AH (H : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Erdos416Explicit.rho^(H*(H-1)/2) * (Erdos416Explicit.gamma / Erdos416Explicit.alpha s)^H *
    ∑ᶠ d : ℕ,
      if Erdos416Explicit.IsTotient d then
        f ((Erdos416Explicit.ell d : ℝ) / d) / d *
          ∑ᶠ T : Finset (Erdos416Explicit.TailDatum H),
            if T.Nonempty ∧ (↑T : Set (Erdos416Explicit.TailDatum H)) ⊆ Erdos416Explicit.witnesses H s d then
              (-1 : ℝ)^(T.card-1) *
               Real.exp (-(Erdos416Explicit.gamma / Erdos416Explicit.alpha s) *
                 ∑' n : ℕ, Erdos416Explicit.rho^(H+n) * Erdos416Explicit.maxD (H+n) T)
            else 0
      else 0

noncomputable def Erdos416Explicit.A (f : ℝ → ℝ) (s : ℝ) : ℝ := limUnder atTop (fun H : ℕ => Erdos416Explicit.AH H f s)

noncomputable def Erdos416Explicit.tupleNormalization (x : ℝ) : ℝ :=
  x / Real.log x * Erdos416Explicit.G x (Erdos416Explicit.m x)

noncomputable def Erdos416Explicit.fk (k : ℕ) (r : ℝ) : ℝ :=
  min 1 (((k : ℝ) + 1) / r) - min 1 ((k : ℝ) / r)

noncomputable def Erdos416Explicit.NStrict (k : ℕ) (x : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter fun v =>
    (v : ℝ) < x ∧ Erdos416Explicit.IsTotient v ∧
      (k : ℝ) * x < (Erdos416Explicit.ell v : ℝ) ∧
      (Erdos416Explicit.ell v : ℝ) ≤ ((k : ℝ) + 1) * x).card : ℝ)

def Erdos416Explicit.HasSeed (k : ℕ) : Prop :=
  ∃ d : ℕ, Erdos416Explicit.IsTotient d ∧ k * d < Erdos416Explicit.ell d

/-- The explicit estimate for Erdős's strict least-preimage interval count. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    TendstoUniformlyOn
      (fun H => Erdos416Explicit.AH H (Erdos416Explicit.fk k))
      (Erdos416Explicit.A (Erdos416Explicit.fk k)) atTop (Set.Ico (0 : ℝ) 1) ∧
    Tendsto (fun x : ℝ =>
      Erdos416Explicit.NStrict k x / Erdos416Explicit.tupleNormalization x -
        Erdos416Explicit.A (Erdos416Explicit.fk k) (Erdos416Explicit.theta x))
      atTop (𝓝 0) ∧
    (Erdos416Explicit.HasSeed k →
      (∃ a b : ℝ, 0 < a ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1,
        a ≤ Erdos416Explicit.A (Erdos416Explicit.fk k) s ∧
          Erdos416Explicit.A (Erdos416Explicit.fk k) s ≤ b) ∧
      Tendsto (fun x : ℝ =>
        Erdos416Explicit.NStrict k x /
          (Erdos416Explicit.tupleNormalization x *
            Erdos416Explicit.A (Erdos416Explicit.fk k) (Erdos416Explicit.theta x)))
        atTop (𝓝 1) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Erdos416Explicit.V x ≤ Erdos416Explicit.NStrict k x ∧
          Erdos416Explicit.NStrict k x ≤ Erdos416Explicit.V x)) ∧
    (¬ Erdos416Explicit.HasSeed k →
      (∀ x : ℝ, 0 < x → Erdos416Explicit.NStrict k x = 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, Erdos416Explicit.A (Erdos416Explicit.fk k) s = 0)) ∧
    ((k = 1 ∨ k = 2) → Erdos416Explicit.HasSeed k)
