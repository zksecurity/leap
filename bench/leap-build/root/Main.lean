import Root

def main (args : List String) : IO Unit := IO.println (" ".intercalate (s!"smoke {Root.value}" :: args))
