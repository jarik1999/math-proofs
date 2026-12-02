import Lean.Replay

open Lean

/-- Include every declaration mentioned by a type or value and the complete
    constructor group when the declaration is an inductive type. -/
partial def collectDeps (env : Environment) (name : Name)
    (seen : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  if seen.contains name then return seen
  let some c := env.find? name | throw <| IO.userError s!"Missing declaration {name}"
  let mut seen := seen.insert name c
  for n in c.getUsedConstantsAsSet do
    seen ← collectDeps env n seen
  match c with
  | .inductInfo info =>
    for n in info.all ++ info.ctors do
      seen ← collectDeps env n seen
  | .quotInfo _ =>
    seen ← collectDeps env `Eq seen
  | _ => pure ()
  return seen

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let tops := [`PrimeSupport.support_obstruction, `PrimeSupport.A353794_squarefree,
    `PrimeSupport.repeated_prime_bound, `PrimeSupport.large_square_divisor,
    `PrimeSupport.count_bound, `PrimeSupport.density_zero,
    `PrimeSupport.mass_F, `PrimeSupport.divisibility_gap, `PrimeSupport.gap_attained,
    `PrimeSupport.sigma_gap, `PrimeSupport.low_abundancy, `PrimeSupport.A353794_prime_power,
    `PrimeSupport.A353794_two_prime_powers, `PrimeSupport.A353794_at_most_two,
    `PrimeSupport.mass_le_nine_iff, `PrimeSupport.divisibility_below_three,
    `PrimeSupport.sigma_divisibility_below_three, `PrimeSupport.A353794_three_prime_powers,
    `PrimeSupport.A353794_at_most_three, `PrimeSupport.abundancy_below_thirteen_fifths,
    `PrimeSupport.deficiency_criterion, `PrimeSupport.exception_iff_perfect_of_three_not_dvd,
    `PrimeSupport.exclude_from_classifications]
  Lean.withImportModules #[{ module := `Deficiency }] {} fun source => do
    let deps ← tops.foldlM (fun seen name => collectDeps source name seen) {}
    IO.println s!"Collected {deps.size} declarations."
    for (name, info) in deps.toList do
      if let .axiomInfo _ := info then
        unless [`propext, `Classical.choice, `Quot.sound].contains name do
          throw <| IO.userError s!"Unexpected axiom {name}"
        IO.println s!"Axiom in dependency closure: {name}"
    let verified ← (← mkEmptyEnvironment).replay deps
    for top in tops do
      let some (.thmInfo result) := verified.toKernelEnv.find? top |
        throw <| IO.userError s!"Missing kernel theorem {top}"
      unless result.type == (deps[top]!).type do
        throw <| IO.userError s!"Kernel theorem type changed for {top}"
      IO.println s!"Kernel replay from an empty environment passed for {top}."
