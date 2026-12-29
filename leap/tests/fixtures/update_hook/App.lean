def main : IO Unit := do
  IO.println s!"{← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE"}"
