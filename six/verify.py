"""Recheck all finite parts of the six-point theorem. Standard Python only."""
import json,lzma
from orders import HERE,checkorders,need
from weights import data,check_trees
from outer6 import outside
def read(name):
    return json.loads(lzma.decompress((HERE/name).read_bytes()))
def tally(tree):
    if tree[0]=='b':
        l,r=tally(tree[3]),tally(tree[4])
        return l[0]+r[0],l[1]+r[1],1+max(l[2],r[2])
    return (1,0,0)if tree[0]=='w' else (0,1,0)
def main():
    cases=data()
    need(sum(map(len,cases.values()))==57)
    checkorders(cases)
    check_trees(read('angular.json.xz'))
    tree=read('last.json.xz')
    outside(tree)
    print('dual leaves, local leaves, depth',tally(tree))
    print('ACCEPT six-point certificate. See README.md for the geometric argument.')
if __name__=='__main__':main()

